# Sensitivity of the fixed standardized Gaussian model, not an estimator
# refit, Ising NIRA, or a bootstrap. W is the partial-correlation network.
ggmnira_attenuation <- function(W, t = seq(0.8, 1, by = 0.01), delta = 1,
                                tol = 1e-10) {
  W <- as.matrix(W)
  stopifnot(is.numeric(W), nrow(W) == ncol(W), nrow(W) >= 2L,
            all(is.finite(W)), max(abs(W - base::t(W))) <= tol,
            max(abs(diag(W))) <= tol, length(t) > 0L, all(is.finite(t)),
            all(t > 0 & t <= 1), length(delta) == 1L, is.finite(delta),
            delta != 0)
  # Remove only roundoff, after checking symmetry and zero diagonal.
  W <- (W + base::t(W))/2
  diag(W) <- 0
  nm <- colnames(W)
  if (is.null(nm)) nm <- as.character(seq_len(nrow(W)))
  do.call(rbind, lapply(t, function(s) {
    C <- tryCatch(chol(diag(nrow(W)) - s*W),
                  error = function(e) stop(sprintf("I - tW not positive definite at t=%g", s)))
    precision_diag <- diag(chol2inv(C))
    score <- delta^2 * precision_diag^2/2
    order_idx <- order(score, decreasing = TRUE)
    data.frame(t = s, first = nm[order_idx[1L]], second = nm[order_idx[2L]],
               first_KL = score[order_idx[1L]], second_KL = score[order_idx[2L]],
               KL_gap = score[order_idx[1L]] - score[order_idx[2L]],
               row.names = NULL)
  }))
}
