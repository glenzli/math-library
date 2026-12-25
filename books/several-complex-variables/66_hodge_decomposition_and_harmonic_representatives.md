# 第六十六章　紧致 Kähler 流形上的调和代表与 Hodge 分解

在上同调中，一个闭形式有许多个相差外微分的代表。上一章确认调和形式不会在同一个类里重复出现，但没有解决每个类是否都能找到这样的代表。紧致流形的椭圆理论补上这一步：先从形式里提取调和部分，再在它的正交补上反解 Laplace 算子。有了唯一代表，复类型在一个具体形式上的分解才能变成上同调群的分解。

## 66.1　可以反解的部分，以及必须留下的部分

设 $M$ 为紧致无边界的定向 Riemann 流形，$\mathcal A^k(M)$ 为光滑复值 $k$ 形式空间，内积用给定度量和体积。令 $\Delta_d=dd^*+d^*d$，其中 $d^*$ 为形式伴随。它形式自伴且非负，因为 $\langle\Delta_d u,u\rangle=\|du\|^2+\|d^*u\|^2$。在非零实余切向量 $\xi$ 处，取 Fourier 主符号约定，$d,d^*$ 的符号为 $i\varepsilon_\xi,-i\iota_\xi$，其中 $\varepsilon_\xi$ 是楔乘，$\iota_\xi$ 用度量对偶向量取收缩。两算子满足
$\varepsilon_\xi\iota_\xi+\iota_\xi\varepsilon_\xi=\|\xi\|^2\mathrm{Id}$，因为收缩楔积时恰有一项收缩到第一枚因子。因此 $\Delta_d$ 的主符号是 $\|\xi\|^2\mathrm{Id}$，所以是椭圆算子。

**外部输入定理（紧流形上自伴椭圆算子的分解）。** 在紧致无边界 Riemann 流形上的光滑有限秩 Hermitian 丛上，若正阶线性微分算子 $P$ 椭圆且形式自伴，则其光滑核为有限维，任一光滑截面可 $L^2$-正交地分成核中的光滑截面与 $P$ 作用在一个光滑截面上的像。此处使用 [Demailly, *Complex Analytic and Differential Geometry*, 2012-06-21 版，第 VI 章推论 (2.4)，第 289–290 页](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=290) 的自伴情形。本章不重证它依赖的椭圆正则性和紧性，只在已经确认形式自伴、椭圆且底空间紧致无边界后使用。

应用于 $P=\Delta_d$，记 $\mathcal H^k_d=\ker\Delta_d$ 与正交投影 $\mathsf H_k$。对任意 $\alpha\in\mathcal A^k(M)$，令 $G_k\alpha$ 为正交于 $\mathcal H^k_d$ 且满足
$\Delta_d G_k\alpha=\alpha-\mathsf H_k\alpha$
的唯一光滑解。存在性来自外部输入，再从任一解减去调和投影；唯一性因为两解的差既调和又与调和空间正交。于是
$$
                  \alpha=\mathsf H_k\alpha
                      +d d^* G_k\alpha+d^* d G_k\alpha .
\tag{66.1}
$$
三项两两正交：调和部分同时 $d$-闭和 $d^*$-闭，所以正交于 $d,d^*$ 的像；而 $d^2=0$ 经伴随关系说明 $d$ 的像正交于 $d^*$ 的像。

## 66.2　闭与恰当，在分解中各对应哪一项

若 $d\alpha=0$，则 $\alpha$ 正交于 $d^*$ 的像，(66.1) 最后一项必须为零。故每个 de Rham $k$ 阶类有调和代表 $\mathsf H_k\alpha$。若一份调和形式是 $d\beta$，则它和自身的内积等于其 $d^*$ 与 $\beta$ 的配对，等于零，故代表唯一。由此
$$
                        H_{\mathrm{dR}}^k(M,\mathbb C)\simeq \mathcal H_d^k.
\tag{66.2}
$$

现在设 $Y$ 是紧致无边界 Kähler 流形。由[第六十五章](65_kahler_identities_and_laplacians.md)，$\Delta_d=2\Delta_{\bar\partial}$ 保持纯型且实际与各型投影交换。它在 $(p,q)$ 形式丛上的主符号仍是标量正倍数，同样可以应用外部输入算子分解。将 (66.1) 的论证用在 $\bar\partial,\bar\partial^*$ 上，证明每个 $H_{\bar\partial}^{p,q}(Y)$ 类也有唯一的 $\bar\partial$-调和代表。由于两类调和条件按 (65.5) 等价，任一 $k$ 次 $d$-调和形式的纯型各部分都调和，反之各调和部分的和仍调和。于是得到 **Hodge 分解**
$$
          H_{\mathrm{dR}}^k(Y,\mathbb C)
                    \simeq \bigoplus_{p+q=k} H_{\bar\partial}^{p,q}(Y).
\tag{66.3}
$$
具体映射可取各纯型的唯一调和代表相加再取 de Rham 类；逆映射先取全局调和代表再按型拆分。设 $h^{p,q}=\dim_{\mathbb C}H_{\bar\partial}^{p,q}$，则复共轭把 $d$-调和 $(p,q)$ 形式送到 $(q,p)$，因为 $\Delta_d$ 的实度量使它与共轭交换。这给 $h^{p,q}=h^{q,p}$。特别在奇数 $k$ 时，(66.3) 没有 $p=q$ 的项，各成对贡献同样大的维数，所以 $b_k=\dim_{\mathbb C}H_{\mathrm{dR}}^k$ 为偶数。

## 66.3　曲线上一阶的两半是什么

设 $C$ 为紧致连通复曲线。任一光滑 Hermitian 度量在复维数一都 Kähler，因为实三形式恒零。其一阶调和形式由两类组成：全纯一形式与它们的共轭。一方面，全纯 $(1,0)$ 形式 $\bar\partial$-闭，且 $\bar\partial^*$ 的目标次数为负，所以调和；另一方面任何 $(1,0)$ 调和形式必 $\bar\partial$-闭，局部系数就是全纯函数。于是
$$
                 b_1(C)=2\,\dim_{\mathbb C}H^0(C,K_C)
                         =2g_{\mathrm{an}}(C).
\tag{66.4}
$$
这把[第五十七章](57_degree_and_canonical_forms_of_plane_curves.md)算出的解析亏格同一阶 de Rham 群的大小联系起来。它依赖紧致 Hodge 分解，不能只从某一图上能够求解 $\bar\partial$ 得到。

## 习题

<div data-mb-exercise="ch66-ex01">

**练习 66.1。** 证明 $dG_k\alpha=G_{k+1}d\alpha$。分别检查两个候选形式的 Laplace 方程，以及它们与调和空间的正交性。

</div>

<div data-mb-exercise="ch66-ex02">

**练习 66.2。** 设 $Y$ 为紧致 Kähler 流形且 $b_3(Y)=10$，$h^{3,0}(Y)=2$。求 $h^{2,1}(Y)$；并说明为什么仅有一般紧致复流形这一假设时，不能用本章理由作同样推断。

</div>

<div data-mb-exercise="ch66-ex03">

**练习 66.3。** 对次数 $d\ge1$ 的光滑平面射影曲线，计算 $b_1(C)$，并列出 $d=1,2,3,4$ 的数值。指出计算中两种互补的类型。

</div>

<div data-mb-exercise="ch66-ex04">

**练习 66.4。** 设 $\Gamma$ 是 $\mathbb C^2$ 中的满实秩格，给紧复环面 $T=\mathbb C^2/\Gamma$ 取平坦 Kähler 度量。证明所有调和形式都有常系数，求 $h^{p,q}(T)$ 和 $b_1(T),b_2(T)$。

</div>

<div data-mb-exercise="ch66-ex05">

**练习 66.5。** 若非空紧致 Kähler 流形的复维数为 $n$，证明 $[\omega^j]\ne0$ 对 $0\le j\le n$ 成立，并说明这为何推出 $h^{j,j}\ge1$。

</div>

[本章习题解答](SOLUTIONS.md#第六十六章)
