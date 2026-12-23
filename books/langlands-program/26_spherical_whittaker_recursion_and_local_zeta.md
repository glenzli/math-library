# 第二十六章　局部 Whittaker 系数为什么给出完整的 Euler 因子

若把上一章的 $K$ 平均换成对上三角幺幂群的带角色积分，右侧的球形对称不变，左侧却不再是常值平均。这一变化会让所有负赋值的对角值消失，并改写半径零处的递推边界。由此得到的系数不再带着球面递推的额外分子，正好可以求和成一个二次 Euler 因子。最后把求和解释成一个实际收敛的乘法积分，并将积分的收敛范围与公式的延续分开。

## 26.1　一个先在收敛区内定义的积分

为直接给出加法特征，取等特征的 $F=\kappa((\varpi))$，其中 $\kappa$ 是 $q$ 元有限域。取非平凡加法角色 $\psi_0:\kappa\to\{w\in\mathbb C:|w|=1\}$（例如用 $\kappa$ 到其素域的非零线性泛函，再取相应单位根），令
$$
\psi(x)=\psi_0([\varpi^{-1}]x).
$$
它在 $\mathcal O$ 上为一，而在 $\varpi^{-1}\mathcal O$ 上非平凡。设 $dx$ 为加法 Haar 测度，$\mathcal O$ 的体积为一。用 $w=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，暂取 $|z|<1$，定义
$$
\Lambda_z(f)=\int_F f(w n(x))\psi(-x)\,dx,\qquad
W_z(g)=\Lambda_z(\pi_z(g)f_z^0).
$$

**引理 26.1（收敛和变换律）。** 在 $0<|z|<1$ 时，$\Lambda_z$ 在 $V_z$ 上绝对收敛；$W_z(n(y)gk)=\psi(y)W_z(g)$，其中 $k\in K$。此外 $W_z(1)=1-q^{-1}z^2$。

**证明。** 若 $\nu(x)=-r<0$，$w n(x)$ 的第二行是 $(1,x)$、行列式为一，故引理 25.1 给出对角比值的赋值 $2r$。若 $x\in\mathcal O$，$w n(x)\in K$。$f$ 在紧群 $K$ 上有界，因为它被某个开子群右固定。于是当 $\nu(x)=-r$ 时 $|f(w n(x))|$ 不超过某个依赖 $f$ 的常数乘 $q^{-r}|z|^{2r}$。该层的测度是 $q^r-q^{r-1}$，所以绝对值积分的远端由收敛几何级数控制。$f$ 在有界部分局部常值，积分亦有限。对 $W_z(g)$ 用 $\pi_z(g)f_z^0\in V_z$ 即得收敛。

在 $W_z(n(y)g)$ 中对 $x$ 作平移 $x+y$，积分值乘 $\psi(y)$；右 $K$ 不变由 $f_z^0$ 给出。求 $W_z(1)$ 时，$\mathcal O$ 上的贡献为一。在任何 $\varpi^{-r}\mathcal O$（$r\ge1$）上，$\psi(-x)$ 的积分为零：用其中一个使角色值不为一的元素平移，积分既保持又乘该非一因子。因此第一层 $\varpi^{-1}\mathcal O\setminus\mathcal O$ 的积分为 $-1$，更外各层的积分为零。各层上 $f_z^0(w n(x))=q^{-r}z^{2r}$，得到 $W_z(1)=1-q^{-1}z^2$。$\square$

## 26.2　负赋值消失与半次幂递推

写 $t_m=\operatorname{diag}(\varpi^m,1)$ 在 $G$ 的像，令 $\lambda=z+z^{-1}$。在收敛范围内 $W_z(1)\ne0$，置 $\widetilde W_z=W_z/W_z(1)$。对任何 $m<0$，有 $n(y)t_m=t_m n(\varpi^{-m}y)$。若 $y\in\varpi^m\mathcal O$，右侧的幺幂元在 $K$ 中，而左侧作用会乘 $\psi(y)$。这样的 $y$ 中可取角色值不为一者，故 $\widetilde W_z(t_m)=0$。

**定理 26.2（秩一球形 Whittaker 公式）。** 对 $m\ge0$，
$$
\widetilde W_z(t_m)=q^{-m/2}\sum_{j=0}^m z^{m-2j}.
\tag{26.1}
$$

**证明。** 上一章的球形 Hecke 特征意味着
$$
\sum_{u\in\kappa}\widetilde W_z(g r_u)+\widetilde W_z(g r_\infty)
=\sqrt q\,\lambda\,\widetilde W_z(g);
$$
因为可以在 $\Lambda_z$ 里面先把右侧的余类代表作用到 $f_z^0$，有限求和与积分交换没有收敛问题。矩阵相乘给
$$
t_m r_u=n(\varpi^m u)t_{m+1},\qquad t_m r_\infty=t_{m-1}
\quad\text{在 }G\text{ 中}.
$$
当 $m\ge0$ 时 $\psi(\varpi^m u)=1$，故前 $q$ 项相同。令 $s_m=q^{m/2}\widetilde W_z(t_m)$，再置 $s_{-1}=0$；递推即为
$$
s_0=1,\qquad s_{m+1}=\lambda s_m-s_{m-1}\quad(m\ge0).
$$
有限 Laurent 和 $S_m(z)=\sum_{j=0}^m z^{m-2j}$ 有同样初值，而且乘 $z+z^{-1}$ 后除了 $S_{m+1}$ 还剩 $S_{m-1}$，这由逐项重叠可见。因此 $s_m=S_m(z)$，不需将两根作差作分母，即使两根相同公式也成立。$\square$

## 26.3　哪些值可延续到收敛域之外

由 Iwasawa 分解，每个 $g$ 都形如 $n(y)t_m k$：上三角矩阵在 $G$ 中可先分成 $n(y)$ 和对角比值，再把该比值的单位部分吸收到右边的 $K$。指数 $m$ 由引理 25.1 唯一确定；当 $m$ 固定，两种 $y$ 给同一右陪集，当且仅当 $n(\varpi^{-m}(y-y'))\in K$，即 $y-y'\in\varpi^m\mathcal O$。这里幺幂矩阵若乘标量后变为整可逆矩阵，其行列式要求标量本身为单位，因此不会改变这个整性条件。

故可对每个 $z\ne0$ 定义一个左 $n(y)$ 变换、右 $K$ 不变的归一函数：在 $t_m$ 处按 (26.1) 和负次零值给出，再乘 $\psi(y)$。当 $m\ge0$ 时同一陪集改变的 $\psi$ 因子为一，$m<0$ 时取零，故定义良好。这个延续在每个固定 $g$ 处是 $z$ 的 Laurent 多项式。它仍满足同一 Hecke 特征关系：$m\ge0$ 已由递推核对；$m\le-2$ 各项为零；$m=-1$ 时仅前一组余类可能贡献，但 $\sum_{\bar u\in\kappa}\psi(\varpi^{-1}u)=0$（非平凡有限加法角色的和为零）。反过来，左变换律、右 $K$ 不变性及 Hecke 特征迫使负次为零并给出同一非负次递推，所以这类归一函数唯一。

这不是说原积分在每个参数都绝对收敛，也不是说每个参数的归一函数总由主级数的球形向量经实际 Whittaker 泛函得到。例如 $z=\sqrt q$ 时 $f_z^0$ 为常值，任何满足 $\Lambda(\pi_z(n(y))f)=\psi(y)\Lambda(f)$ 的泛函都须在该常值向量上为零，而延续的归一函数在单位元仍为一。一般 Casselman–Shalika 公式另有更广的适用框架；这里仅从秩一的有限递推和一个收敛区中的积分得到公式。参见 [Paul Garrett，Standard p-adic integrals for GL(2)](https://www-users.cse.umn.edu/~garrett/m/v/padic_standard.pdf) 的同类球形 Whittaker 计算。

## 26.4　局部 ζ 积分

对乘法 Haar 测度 $d^\times a$ 取 $\mathcal O^\times$ 的体积为一。把 $t(a)=\operatorname{diag}(a,1)$ 看成 $G$ 中的元素，并用上述归一函数，定义
$$
Z(s)=\int_{F^\times}\widetilde W_z(t(a))\,|a|^{s-1/2}\,d^\times a .
$$
在 $\varpi^m\mathcal O^\times$ 上 $\widetilde W_z(t(a))=\widetilde W_z(t_m)$，因为对角单位属于 $K$。每个这样的乘法陪集都有体积一；负次值为零，非负次的 $q^{-m/2}$ 恰与模长权里的半次抵消。于是令 $u=q^{-s}$，得到
$$
Z(s)=\sum_{m\ge0}S_m(z)u^m=\frac{1}{(1-zu)(1-z^{-1}u)}.
$$
级数至少在 $|u|\max(|z|,|z^{-1}|)<1$ 时绝对收敛，因为 $|S_m(z)|\le(m+1)\max(|z|,|z^{-1}|)^m$；分式由上一节递推的初值给出。它与第24章的球面级数共享分母，但这里确实没有额外分子：$m=-1$ 的消失给出的初值不同。这就是这个归一化局部积分所产生的 Euler 因子。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 在 $0<|z|<1$ 时不使用 Hecke 递推，直接按 $\nu(x)$ 分层计算 $W_z(t_2)$，再除以 $W_z(1)$ 与 (26.1) 比较。可先证明 $w n(x)t_2$ 的对角比值赋值为 $2-2\min\{2,\nu(x)\}$。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 取 $\kappa=\mathbb F_2$、$z=2$，以唯一非平凡加法角色定义 $\psi$。求延续的 $\widetilde W_z(t_1),\widetilde W_z(t_2)$ 和 $\widetilde W_z(n(\varpi^{-1})t_1)$，并说明为何不能直接援引原积分的绝对收敛。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 将角色改为 $\psi_j(x)=\psi(\varpi^j x)$，$j\in\mathbb Z$。验证 $W'_j(g)=\widetilde W_z(t_jg)$ 具有相应左变换律及原 Hecke 特征关系。求它的对角值从哪一个指数开始可以非零；例示即使 $W'_j$ 非零，也可能 $W'_j(1)=0$。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 取 $q=2,z=3$。确定局部 ζ 积分绝对收敛所允许的全部 $s\in\mathbb C$，并写出该域上的分式。特别检查收敛边界上的项是否趋零。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 分别取 $z=1$ 和 $z=-1$，直接从有限和计算 $\widetilde W_z(t_m)$ 与 $Z(s)$。与第24章同一参数的径向球形函数比较 $m=1$ 的值，指出一个导致二者不同的边界条件。

</div>
