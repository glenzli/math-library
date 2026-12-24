# 第四十一章　对角线对偶类与 Lefschetz 上同调迹

上一章把图像与对角线的干净相交写成超额法丛的 Chern 类，从而能够逐个固定分支地计算交数。但若我们只知道一个连续映射在上同调上的作用，是否仍然能得到相同的交数？关键是对角线对偶类本身可以用 Poincaré 对偶的成对基底完全写出来。将这一表达式拉回映射的图像，就会把双线性配对变成线性变换的迹。这样不需要预先找到固定点，也不要求映射横截对角线。本章在偶数实维闭定向流形中证明公式，明确其中的 Koszul 符号，并把它与上一章的局部交数联系起来。

## 41.1　对偶基底写出对角线

设 $X$ 为连通闭定向光滑流形，实维 $d=2n$。本章先取有理上同调；Poincaré 对偶与 Künneth 同构在该系数域上成立，且没有 Tor 项。记
$$
b_k=\dim_{\mathbb Q}H^k(X;\mathbb Q),
$$
并在每个次数 $k$ 取基底 $u_{k,1},\ldots,u_{k,b_k}$。由 Poincaré 对偶存在唯一对偶基底 $v_{k,1},\ldots,v_{k,b_k}$，属于 $H^{d-k}(X;\mathbb Q)$，满足
$$
\int_X u_{k,i}\smile v_{k,j}=\delta_{ij}.
\tag{41.1}
$$
在 $X\times X$ 上记两投影为 $p_1,p_2$，对角线嵌入为 $\iota:X\to X\times X$，总空间用第一、第二因子的乘积定向。对角线用 $X$ 的原定向，其对偶类记 $\delta=\iota_!1$。

**定理 41.1（偶维对角线的对偶基公式）。** 有
$$
\delta=\sum_{k=0}^d\sum_{j=1}^{b_k}
p_1^*v_{k,j}\smile p_2^*u_{k,j}.
\tag{41.2}
$$

**证明。** 由 Gysin 投影公式，对任意次数和为 $d$ 的 $\alpha,\beta$，有
$$
\int_{X\times X}(p_1^*\alpha\smile p_2^*\beta)\smile\delta
=\int_X\alpha\smile\beta .
\tag{41.3}
$$
Künneth 同构和偶维 Poincaré 对偶表明，只需验证右端候选类满足这些配对，即能证明它是 $\delta$。根据线性，只需取 $\alpha=u_{k,i}$、$\beta=v_{k,l}$。与候选类配对时，因两个因子的顶次条件，只有同一个 $k$ 的项能贡献。在把 $p_2^*v_{k,l}$ 移过 $p_1^*v_{k,j}$ 时出现符号 $(-1)^{(d-k)^2}=(-1)^k$；两因子分别积分得到 $\int_Xu_{k,i}v_{k,j}=\delta_{ij}$ 和 $\int_Xv_{k,l}u_{k,j}=(-1)^{(d-k)k}\delta_{jl}=(-1)^k\delta_{jl}$。故总符号为正，配对值为 $\delta_{il}$，即 (41.3) 的右端。证毕。

这里的基底次序很重要：如果把两个因子的 $u,v$ 互换，就要重新计算分次交换符号。式 (41.2) 没有显式的交错符号，是因为偶数实维和 (41.1) 指定了对偶配对的顺序；迹公式里的交错符号将在图像拉回后自动出现。

## 41.2　图像拉回给交错迹

设 $f:X\to X$ 为连续映射，图像映射 $\gamma_f(p)=(p,f(p))$。定义
$$
L(f)=\sum_{k=0}^d(-1)^k
\operatorname{tr}\bigl(f^*:H^k(X;\mathbb Q)\to H^k(X;\mathbb Q)\bigr)
\tag{41.4}
$$
为 Lefschetz 数。

**定理 41.2（图像交数的上同调迹公式）。** 无需固定点正则性，有
$$
\int_X\gamma_f^*\delta=L(f).
\tag{41.5}
$$
若 $f$ 光滑，则其左端等于有向图像 $G_f\subset X\times X$ 与对角线的交乘积评价。

**证明。** 由 (41.2)，图像拉回得到 $\sum_{k,j}v_{k,j}\smile f^*u_{k,j}$。在次数 $k$ 的基底中写 $f^*u_{k,j}=\sum_i a_{ij}^{(k)}u_{k,i}$。则
$$
\begin{aligned}
\int_X\sum_jv_{k,j}\smile f^*u_{k,j}
&=\sum_{i,j}a_{ij}^{(k)}(-1)^{(d-k)k}
\int_Xu_{k,i}\smile v_{k,j}\\
&=(-1)^k\sum_j a_{jj}^{(k)}.
\end{aligned}
$$
对 $k$ 求和即是 (41.4)。对于光滑映射，其图像为闭嵌入子流形，取由第一投影同构得到的原定向，投影公式正给 $\int_{X\times X}[G_f]\smile[\Delta]=\int_X\gamma_f^*\delta$。证毕。

虽然定义采用有理系数，但 $L(f)$ 实为整数。短证明是：对角线的对偶类来自整数上同调，其拉回也为整数类，评价于整数基本类得整数；将其系数扩张到有理数后便是 (41.5)。并不需要逐个用有理矩阵证明迹整数性，不过由于去挠后的整数上同调给自由格，这也可逐次数直接看出。

## 41.3　没有固定点时为何迹必须相消

对角线的 Thom 类原先属于相对上同调 $H^d(X\times X,(X\times X)\setminus\Delta;\mathbb Z)$。其绝对像就是 $\delta$，所以在对角线补空间上的限制为零。

**推论 41.3（Lefschetz 固定点存在性）。** 若 $L(f)\ne0$，则 $f$ 至少有一个不动点。

**证明。** 若 $f$ 无不动点，则 $\gamma_f$ 的像完全落在对角线的补空间，因此 $\gamma_f^*\delta=0$。由 (41.5)，$L(f)=0$，矛盾。证毕。

这给出的是存在性而非充要条件：例如偶维环面上的恒等映射 $L=\chi=0$，却将每一点固定。也不能从 $L(f)$ 的数值未经局部分析便推出确切固定点个数，尤其当不同固定点具有不同局部符号时。

同伦的两个映射在上同调诱导作用相同，故 Lefschetz 数是同伦不变量。特别地 $L(\operatorname{id})=\sum_k(-1)^kb_k=\chi(X)$，与第四十章对角线自交公式一致。常值映射的 Lefschetz 数为一：其在正次数的上同调作用因经过一点而为零，在次数零却是恒等。故这些两个极端的例子也符合不动点行为。

## 41.4　乘积与若干计算

**命题 41.4（乘积 Lefschetz 数）。** 对偶数实维闭定向流形 $X,Y$ 的连续自映射 $f,g$，有
$$
L(f\times g)=L(f)L(g).
\tag{41.6}
$$

**证明。** 通过有理 Künneth 同构，
$$
H^k(X\times Y;\mathbb Q)\cong
\bigoplus_{i+j=k}H^i(X;\mathbb Q)\otimes H^j(Y;\mathbb Q).
$$
在该分解下 $(f\times g)^*$ 是各 $f^*\otimes g^*$ 的直和。张量积矩阵的迹等于迹的积（取张量基底可直接看对角元），直和则使迹相加。因此交错迹对每对次数贡献 $(-1)^{i+j}$ 乘两个迹的积，合并有限和便得到 (41.6)。证毕。

对于偶维球面 $S^{2n}$（$n\ge1$），若 $f$ 的拓扑度为 $D$，只有零次和顶次两个上同调组非零，所以 $L(f)=1+D$。反极映射的度为 $-1$，所得 Lefschetz 数为零，确实不保证固定点。这里反极映射无固定点，但其他度为 $-1$ 的映射可能存在固定点。

在闭连通定向曲面 $\Sigma_g$ 上，若自映射 $f$ 的 $H^1$ 作用矩阵为 $A$，拓扑度为 $D$，则
$$
L(f)=1-\operatorname{tr}(A)+D.
\tag{41.7}
$$
这个负号只来自一次上同调。如果 $f$ 是定向保持微分同胚，则 $D=1$，只需要迹便可计算 $L(f)$。下一章将通过局部交指数进一步解释这些整数的具体固定点贡献。

## 习题

<div data-mb-exercise="ch41-ex01" data-mb-answer="ch41-ex01-answer">

**习题 41.1。** 写出 $S^2$ 的对角线对偶类，并直接核对任意度 $D$ 的自映射的图像拉回积分。

</div>

<div data-mb-exercise="ch41-ex02" data-mb-answer="ch41-ex02-answer">

**习题 41.2。** 在定向二环面上，取一次基底 $a,b$ 满足 $\int a\smile b=1$。求对角线对偶类并解释一次部分的符号。

</div>

<div data-mb-exercise="ch41-ex03" data-mb-answer="ch41-ex03-answer">

**习题 41.3。** 对亏格为 $g$ 的定向闭曲面的恒等映射，应用式 (41.7) 算 $L$。若映射同伦到常值映射，又是多少？

</div>

<div data-mb-exercise="ch41-ex04" data-mb-answer="ch41-ex04-answer">

**习题 41.4。** 对 $S^2\times S^4$ 的乘积映射，两因子的拓扑度分别为 $-1$、$3$。计算 Lefschetz 数，并说明结果是否能保证不动点。

</div>

<div data-mb-exercise="ch41-ex05" data-mb-answer="ch41-ex05-answer">

**习题 41.5。** 在闭定向曲面上，若某个定向保持自同胚在 $H^1$ 上的迹为 $-3$，求其 Lefschetz 数。由本章可断言至少多少不动点？是否已得到确切个数？

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
