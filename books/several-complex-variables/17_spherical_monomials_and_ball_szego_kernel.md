# 第十七章　从环面换成单位球面，为什么重现核不再逐坐标相乘

多圆盘允许所有坐标的模同时等于一；在单位球面上，只有它们的模平方和等于一。同样写 $z_1^n$，它在环面上的模总是一，在单位球面上却往往小得多。要知道边界测量到底给每个次幂多大权重，可以先在各坐标独立的复高斯积分中求权重，再把径向变量剥掉。这样既算出球的核，也解释了坐标乘法行为为什么变了。

## 17.1　用高斯积分把球面角度从径向分离

设 $\mathbb B^d=\{z\in\mathbb C^d:\|z\|<1\}$，球面 $S^{2d-1}=\partial\mathbb B^d$ 上的面积概率测度记为 $d\sigma_S$。定义 $H^2(\mathbb B^d)$ 如[上一章](16_hardy_spaces_polydisk_and_torus_boundary.md)，只是把 (16.1) 的环面换成球面。内积仍对第一变量线性。

**定理 17.1（球面单项式的准确权重）。** 球面上不同的单项式彼此正交，且
$$
m_\alpha:=\int_{S^{2d-1}}|\zeta^\alpha|^2\,d\sigma_S(\zeta)
=\frac{(d-1)!\,\alpha!}{(d-1+|\alpha|)!},
\qquad
\alpha!=\prod_j\alpha_j! .
\tag{17.1}
$$
若 $f(z)=\sum_\alpha a_\alpha z^\alpha$ 在球内全纯，则 $\|f\|_{H^2}^2=\sum_\alpha |a_\alpha|^2m_\alpha$。有限时，其球面径向边界值在 $L^2(d\sigma_S)$ 中存在，属于球面单项式的闭线性张成。

**证明。** 独立旋转任一个坐标保持球面面积测度；若两个多重指标在那个坐标的次数不同，内积乘任意非固定相位因子而必须仍不变，所以内积为零。对角权重用同一个复高斯积分作两种分离：
$$
\int_{\mathbb C^d}e^{-\|z\|^2}|z^\alpha|^2\,dV(z)
=\pi^d\prod_j\alpha_j! .
$$
其中一维极坐标积分为 $\pi\int_0^\infty e^{-t}t^{\alpha_j}\,dt=\pi\alpha_j!$，最后一步可反复分部积分。若改用全空间极坐标，右侧还等于 $|S^{2d-1}|\,m_\alpha \int_0^\infty e^{-r^2}r^{2d-1+2|\alpha|}\,dr$，其中 $|S^{2d-1}|$ 是未归一化的球面面积。对 $\alpha=0$ 写同一式作比例，径向积分的比为 $(d-1+|\alpha|)!/(d-1)!$，于是得到 (17.1)。

为了说明可逐项用正交性，先在原点一个小多圆盘写出 Taylor 展开，然后按总次数分成齐次多项式 $P_k$。对 $0<\rho<R<1$、$\|z\|\le\rho$，一元函数 $\lambda\mapsto f(\lambda z)$ 在 $|\lambda|\le R/\rho$ 上有统一上界 $M_R=\sup_{\|w\|\le R}|f(w)|$；它的第 $k$ 个 Taylor 系数就是 $P_k(z)$。Cauchy 估计给 $|P_k(z)|\le M_R(\rho/R)^k$，所以其和在每个闭内球一致收敛、且等于 $f(z)$（取 $\lambda=1$）。因此
$$
\int_{S^{2d-1}}|f(r\zeta)|^2\,d\sigma_S
=\sum_\alpha |a_\alpha|^2m_\alpha r^{2|\alpha|}.
$$
再令 $r\uparrow1$ 得范数公式。若总和有限，边界级数 $\sum_\alpha a_\alpha\zeta^\alpha$ 在 $L^2$ 中收敛，且 $f(r\cdot)$ 到它的误差平方是 $\sum_\alpha |a_\alpha|^2m_\alpha(1-r^{|\alpha|})^2$，以有限部分加小尾段验证趋于零，与上一章的论证相同。

## 17.2　按总次数合并，就得到内积的一个负幂

**定理 17.2（单位球的 Szegő 核）。** 每列满足 $\sum_\alpha |a_\alpha|^2m_\alpha<\infty$ 的系数都给出唯一的 $H^2(\mathbb B^d)$ 函数。球的重现核与取值泛函范数是
$$
S_{\mathbb B^d}(z,w)=\bigl(1-\langle z,w\rangle\bigr)^{-d},
\qquad
\|\operatorname{ev}_w\|^2=(1-\|w\|^2)^{-d},
\qquad
\langle z,w\rangle=\sum_j z_j\bar w_j .
\tag{17.2}
$$

**证明。** 用 (17.1) 得
$$
\sum_{|\alpha|=k}\frac{z^\alpha\bar w^\alpha}{m_\alpha}
=\frac{(d-1+k)!}{(d-1)!\,k!}\left(\sum_j z_j\bar w_j\right)^k .
$$
这是多项式公式；若各项取绝对值，把 $\langle z,w\rangle$ 换成 $\sum_j|z_jw_j|\le\|z\|\|w\|<1$，可知总级数绝对收敛。再对 $k$ 求和，由负整数幂的幂级数（也可对几何级数求 $d-1$ 次导数）得 (17.2) 的核式。令 $w=z$，便知 $\sum_\alpha|z^\alpha|^2/m_\alpha=(1-\|z\|^2)^{-d}$ 在每个闭内球有界。Cauchy–Schwarz 用于系数尾段，给 $\sum_\alpha a_\alpha z^\alpha$ 在每个闭内球的一致绝对收敛，因为第一因子是加权系数平方和的尾段。于是得到全纯函数，并由定理 17.1 确认范数；其唯一性来自 Taylor 系数。用加权系数内积，与核 $\sum_\alpha z^\alpha\bar w^\alpha/m_\alpha$ 配对就得到 $f(w)$。核函数范数平方为它在 $w$ 的值，Cauchy–Schwarz 的等号由核自身给出，故得到取值范数。

## 17.3　边界权重怎样改变坐标乘法

**命题 17.3（坐标整体保范，而单坐标通常不保范）。** 在球上，乘以坐标 $z_j$ 后，单项式的平方范数比例是
$$
\frac{\|z_j z^\alpha\|_{H^2}^2}{\|z^\alpha\|_{H^2}^2}
=\frac{\alpha_j+1}{d+|\alpha|}.
\tag{17.3}
$$
对任意 $f\in H^2(\mathbb B^d)$ 都有 $\sum_{j=1}^d\|z_jf\|_{H^2}^2=\|f\|_{H^2}^2$。若取球内**体积概率测度**改定义 Bergman 范数，则其单项式平方范数是
$$
\frac{d}{d+|\alpha|}\,m_\alpha .
\tag{17.4}
$$

**证明。** (17.3) 从 (17.1) 直接相除，因而每个坐标乘法都不增范数。对任意系数列，将各坐标乘法后的平方范数相加，每个 $\alpha$ 的比例之和是 $(|\alpha|+d)/(d+|\alpha|)=1$。这也可从球面恒等式 $\sum_j|\zeta_j|^2=1$ 直接读出：$z_j f$ 的径向函数 $r\zeta_j f(r\zeta)$ 在 $L^2$ 中趋于 $\zeta_j f^\partial(\zeta)$。最后，按概率体积分时径向密度为 $2d\,r^{2d-1}$，因此 (17.1) 乘上 $\int_0^1 2d\,r^{2d-1+2|\alpha|}\,dr=d/(d+|\alpha|)$，给 (17.4)。

这说明球上乘单坐标与多圆盘环面上的乘法不同。比如 $d>1$ 时，函数 $1$ 经乘 $z_j$ 的平方范数从一降为 $1/d$；在环面上乘 $\zeta_j$ 却处处保持模。球和多圆盘的 Szegő 核长得不同，反映的正是两套边界正交权重，而不是对同一个核选择了不同常数。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 在三维复球上求 $z_1z_2^2z_3$ 的 Hardy 范数平方、体积归一化的 Bergman 范数平方；若逐个乘 $z_1,z_2,z_3$，Hardy 范数平方分别乘多少？

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 给定 $b=(b_1,\ldots,b_d)\in\mathbb C^d$，在球的 Hardy 空间求线性泛函 $f\mapsto\sum_j b_j\,\partial_jf(0)$ 的范数，并给出 $b\ne0$ 时的单位极值函数。多圆盘维数相同，答案有何变化？

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 当 $d>1$，证明乘坐标 $z_j$ 的算子范数为一，但不是等距映射，也不存在把所有范数从下方乘同一正系数的界。用恰当的单项式分别验证三条结论。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 对 $f(z)=1/(1-z_1)$，按 $d=1,2$ 和 $d\ge3$ 判断球的 $H^2$ 与归一化 $A^2$ 归属，并计算有限时的范数平方。可用 $\int_0^1 t^n(1-t)^k\,dt=n!k!/(n+k+1)!$；这个等式也能反复分部积分得到。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 若 $d>1$，令 $w=(r/\sqrt d,\ldots,r/\sqrt d)$、$0<r<1$。比较两域 Hardy 取值范数平方在该路径上随 $r\uparrow1$ 的行为。为什么这与 $\mathbb B^d\subset\mathbb D^d$ 不矛盾？

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
