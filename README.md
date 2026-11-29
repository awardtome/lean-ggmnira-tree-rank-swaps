# Rank Reversals in Gaussian Network Perturbation on Trees（树形高斯网络虚拟扰动的排名反转）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

## Result at a glance（成果概览）

- **Mathematical statement:** A positive weighted tree realizes prescribed exchanges of the globally highest model-based joint KL perturbation score under common partial-correlation attenuation and joint restandardization.
- **Proof idea:** Use the diagonal of the resolvent of the attenuated weighted adjacency and construct two dominating centers with a prescribed difference. The package explains separately how this quantity maps to KL and predictability.
- **Formal scope:** `GGMNIRA.prescribedTreeGGMNIRA` and `strict_switch_sign` verify the construction and strict order change. This is not a real intervention result; the full general sharpness argument includes a separate cofactor step.

## Files and reproducibility（源文件与复现）

- **Lean source:** [GGMNIRAAlgebra.lean](GGMNIRAAlgebra.lean), [GGMNIRADominance.lean](GGMNIRADominance.lean), [GGMNIRAModel.lean](GGMNIRAModel.lean), [GGMNIRANormalize.lean](GGMNIRANormalize.lean), [GGMNIRAPoles.lean](GGMNIRAPoles.lean), [GGMNIRAPositive.lean](GGMNIRAPositive.lean), [GGMNIRASchur.lean](GGMNIRASchur.lean), [GGMNIRASensitivity.lean](GGMNIRASensitivity.lean), [GGMNIRATheorem.lean](GGMNIRATheorem.lean), [GGMNIRATopPair.lean](GGMNIRATopPair.lean), [GGMNIRATree.lean](GGMNIRATree.lean), [GGMNIRAWeights.lean](GGMNIRAWeights.lean).
- **Archived Lean output:** [verification.txt](verification.txt).
- **Toolchain:** Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. See the reproduction instructions below for the exact command; optional computer searches and simulations are not premises of the Lean proof.
- **Integrity:** Run `sha256sum -c SHA256SUMS` to verify this copy. No claim of publication priority is made. Related literature and proof limitations appear in the detailed notes below.

## Full mathematical notes（完整数学说明）

## 命题与验证范围

给定任意整数 $k\ge1$ 和互异的 $0<r_1<\cdots<r_k<1$，存在一个固定的正权树 $W$，有 $2k+3$ 个节点。其中两个相邻节点 $u,v$，在偏相关统一取为 $tW_{ij}$ 时（$0<t\le1$），在 GGMNIRA 单节点联合 KL 与 GGM 可预测性两种排名中都始终严格超过其他节点，且恰好在 $t=r_j$ 并列、首位互换。

Lean 检查了实际有限矩阵的构造、正定性、标准化、逆矩阵、偏相关恰等于 $tW_{ij}$、所有外围节点的严格劣势、两中心排名的精确符号和指定根两侧变号。主定理是 **GGMNIRA.prescribedTreeGGMNIRA**，局部变号定理是 **GGMNIRA.strict_switch_sign**，都在 GGMNIRATheorem.lean 中。主定理精确控制符号；互异条件用于保证每个根为单根。分数使用文献中的公式，未在 Lean 中从概率分布的 KL 定义重新推导；节点数下界是下文纸笔证明，未全部形式化。

## 数学证明

令 $A(t)=I-tW$、$R=A^{-1}$、$D=\operatorname{diag}(R_{ii})$。标准化协方差和精度分别为
$$
\Sigma=D^{-1/2} R D^{-1/2},\quad
\Theta=D^{1/2} A D^{1/2}.
$$
所以 $\Sigma_{ii}=1$，$\Theta_{ii}=R_{ii}$，且 $-\Theta_{ij}/\sqrt{\Theta_{ii}\Theta_{jj}}=tW_{ij}$（$i\ne j$）。对统一非零扰动强度 $\delta$，联合 $KL_i=\delta^2\Theta_{ii}^2/2$；可预测性为 $1-1/\Theta_{ii}$。两者均随正的 $\Theta_{ii}$ 严格递增。

用权重 $1/2$ 连接两个中心。再接一条单边臂和 $k$ 条双边臂，每条臂只接到一个中心。任选互异 $a_j\in(0,1/64]$，令双边臂的外侧边权为 $\sqrt{a_j}$。定义
$$
x=t^2,\qquad P(x)=\prod_{j=1}^k(x-r_j^2),\qquad H(x)=\prod_{j=1}^k(1-a_j x).
$$
由于 $P,H$ 同阶，部分分式分解为
$$
P(x)/H(x)=c_0+\sum_{j=1}^k c_j/(1-a_jx).
$$
常数 $c_0$ 是两首项系数之比。清除分母，在 $x=1/a_j$ 处取值可得到 $c_j=P(1/a_j)/\prod_{i\ne j}(1-a_i/a_j)$。各系数非零。按 $c_j$ 的正负把对应的臂接到 $u$ 或 $v$，单边叶用 $c_0$。令各臂内侧边权为 $\sqrt{|c_j|/M}$，使用同一充分大的 $M>0$，保证每条内侧边至多 $1/16$，其总和不超过 $1/4$。于是 $W$ 非负对称，行和不超过 $3/4$，$A(t)$ 正定。

消去所有臂后，中心的 Schur 补为 $K=\left(\begin{smallmatrix}1-xU&-t/2\\-t/2&1-xV\end{smallmatrix}\right)$。左右臂贡献的差恰为 $U-V=P(x)/(M H(x))$。解两列线性系统，得到
$$
R_{uu}(t)-R_{vv}(t)=
\frac{t^2\prod_{j=1}^k(t^2-r_j^2)}{M H(t^2)\det K(t)}.
$$
分母严格为正。任何一个中心的分数 $R_{ii}$ 至少为 $1+t^2/4$。相比之下，外围分数可写成 $(1-xa_j)^{-1}+x w_j^2 q_i^2 R_{ss}$，其中 $s$ 是其中心，$q_i$ 是 $1/(1-xa_j)$ 或 $t\sqrt{a_j}/(1-xa_j)$；单叶相应取 $a_j=0$ 与 $q_i=1$。用 $R_{ss}<4$、$w_j\le1/16$、$q_i\le64/63$ 可得所有外围 $R_{ii}<1+t^2/16$。故分子不仅决定这对节点的相对排名，也决定全网第一。每个 $r_j$ 都是单根，恰在这些位置严格换位。

## 最小节点数（纸笔下界）

对任何固定的 $n$ 节点加权二部图，$R_{ii}(t)=g_i(t)/\det A(t)$，$g_i(t)=\det(I-t W_{-i})$ 是删除 $i$ 后的主子式。二部图的两个颜色取对角符号 $+1,-1$，用此符号矩阵共轭可把 $W_{-i}$ 变成 $-W_{-i}$，故 $g_i(t)=g_i(-t)$。而 $g_i(0)=1$，次数至多 $n-1$。若固定两节点至少严格换位一次，其 $g_u-g_v$ 非零。除去必有的 $t^2$ 后，把它视为 $t^2$ 的多项式，次数至多 $\lfloor(n-1)/2\rfloor-1$。因此 $k$ 个互异正换位点要求 $n\ge2k+3$。上述正权树达到这个下界；完整主子式证明未在本包中形式化。

## 复验与相关工作

工具链是 Lean 4.24.0，mathlib 提交 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。如未安装 Lake/Lean，可先用 elan 安装对应版本。在本目录运行：

    lake update
    lake exe cache get Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.Data.Real.Sqrt Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Algebra.Polynomial.Roots Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.BigOperators.Field Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.BigOperators
    lake env bash verify.sh
    python3 check_sharp_example.py
    sha256sum -c SHA256SUMS

log 记录主定理及各依赖验证，无 sorryAx 或自设公理。精确有理数例子中 $k=2$，7 个节点，在 $t=1/3,2/3$ 精确并列。旧的 8 节点检查不是本包主结论。

- [Wu、Wang、Liu 的 GGMNIRA 预印本 v2](https://arxiv.org/html/2607.00915#S1.SS2.SSS2)，公式 (11)、(15)、(16) 提供分数及排名等价关系。
- [Deniskin 与 Benzi，Journal of Combinatorics，§2.4](https://doi.org/10.4310/JOC.2023.v14.n4.a2)：同一逆矩阵对角量在图论中称为 resolvent centrality；其主子式公式与一般并列次数界均是已知。定向检索未找到本构造的同一任意换位点、始终全网领先、尖锐节点数结果或对应公开 Lean 证明。这不构成首创认定。

实践上，这说明固定模型的非线性排名可以随统一偏相关衰减改变，不代表频率、真实干预效应或抽样不确定性。固定社团下的一步 EI、一步桥接 EI 和 strength 会整齐地按 t 缩放，排名不会因此改变。可用 attenuation_check.R 对输入的固定 GGM 做敏感性检查（本会话未运行 R），或用 check_certificate.py 核对预印本示例的保守区间（仅用公开预印本的四舍五入摘要，非重拟合）。
