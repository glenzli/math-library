# 第一百三十一章 Cantor Julia 系统的解析压力、渐近方差及压力二阶导数正性

第126章证明了压力 $P(s)$ 的严格凸性和一阶可微性。严格凸函数的二阶导数未必处处为正，也不能由严格凸性直接推出实解析性。本章以上一章归一化转移算子的谱隙为基础，通过复 Banach 空间中的解析扰动建立压力的实解析性，并将二阶导数表示为 Lyapunov 部分和的渐近方差。最后利用零方差的连续余边界判据，证明本二次 Cantor Julia 系统的压力二阶导数处处为正。

## 131.1 解析算子族与首特征对的扰动

固定任意实参数 $s_0$。沿用上一章的 Lipschitz Banach 空间 $\mathcal B$、转移算子 $\mathcal L_{s_0}$、首特征值 $\lambda=e^{P(s_0)}$、正特征函数 $h$ 与归一化算子 $\mathcal P$，其唯一不变概率为 $\nu=\nu_{s_0}$。定义有界线性泛函

$$
\ell(f)=\int f/h\,d\nu.
$$

因为 $\ell(h)=1$，并且 $\mathcal L_{s_0}f=\lambda h\mathcal P(f/h)$，所以 $\ell(\mathcal L_{s_0}f)=\lambda\ell(f)$。上一章的谱隙保证 $\lambda I-\mathcal L_{s_0}$ 在闭子空间 $\ker\ell$ 上可逆：通过乘 $h$ 共轭至 $\lambda(I-\mathcal P)$ 在 $\nu$ 均值零的子空间上的作用，那里 $\sum_{n\ge0}\mathcal P^n$ 在算子范数收敛。记 $M_h$ 为乘以 $h$ 的算子，则限制于 $\ker\ell$ 的逆为 $\lambda^{-1}M_h(\sum_{n\ge0}\mathcal P^n)M_h^{-1}$，其中级数在 $\ker\nu$ 上作用。

对复参数 $z$，定义

$$
\mathcal L_z f(\omega)=\sum_i e^{-z\phi(i\omega)}f(i\omega).
$$

$\mathcal B$ 是 Banach 代数，因为 $\|fg\|_{\mathcal B}\le\|f\|_{\mathcal B}\|g\|_{\mathcal B}$。指数级数 $\sum_{j\ge0}(-z\phi)^j/j!$ 在其范数下局部一致绝对收敛，因此 $z\mapsto\mathcal L_z$ 是整个复平面上的解析有界算子族。

以下使用复 Banach 空间解析隐函数定理：若解析映射关于待解变量的偏 Fréchet 微分在所考察点为有界线性同构，则在该点邻域存在唯一解析解分支。考虑

$$
\mathcal G(z,f,\xi)=(\mathcal L_z f-\xi f,\ell(f)-1)
\in\mathcal B\times\mathbb C .
$$

在 $(s_0,h,\lambda)$ 它为零，而对 $(f,\xi)$ 的偏微分为

$$
(u,b)\longmapsto((\mathcal L_{s_0}-\lambda I)u-bh,\ell(u)).
$$

验证上述微分为同构。给定 $(v,c)$，应用泛函 $\ell$ 得 $b=-\ell(v)$，再将 $u=ch+u_0$、$u_0\in\ker\ell$ 代入，得到

$$
(\mathcal L_{s_0}-\lambda I)u_0=v-\ell(v)h .
$$

右端属于 $\ker\ell$。由上述逆算子的存在性和有界性，可得唯一 $u_0$。因此解析隐函数定理的条件成立，存在解析解 $\xi(z),f_z$，满足 $\xi(s_0)=\lambda,f_{s_0}=h$ 及

$$
\mathcal L_z f_z=\xi(z)f_z,\qquad \ell(f_z)=1.
$$

## 131.2 压力的实解析性

对充分接近 $s_0$ 的实数 $s$，$\mathcal L_s$ 与 $\ell$ 均与复共轭相容。由解析解的局部唯一性，$(\overline{f_s},\overline{\xi(s)})=(f_s,\xi(s))$，故两者均取实值。由连续性及 $h$ 的严格正下界，$f_s$ 在整个 $\Sigma$ 上严格为正，且 $\xi(s)>0$。

由比较 $f_s$ 的上、下界，存在 $c_s,C_s>0$ 使 $c_s f_s\le1\le C_s f_s$（常数与 $\omega,n$ 无关）。因 $\mathcal L_s$ 为正算子，

$$
c_s\xi(s)^n f_s\le\mathcal L_s^n1\le C_s\xi(s)^n f_s.
$$

另一方面第130章由几何压力给 $\mathcal L_s^n1\asymp e^{nP(s)}$，所以取对数、除以 $n$ 并令 $n\to\infty$ 即 $\xi(s)=e^{P(s)}$。故 $P(s)=\log\xi(s)$ 在 $s_0$ 附近实解析。由于 $s_0$ 任意，得到

$$
\boxed{P\text{ 在 }\mathbb R\text{ 上实解析}.}
$$

上述证明利用谱隙构造首特征对的解析分支，而不仅是压力的凸变分表示。因此可对相应特征方程作二阶微分。

## 131.3 压力二阶导数的相关函数级数

为简化记号，仍固定 $s_0$，所有期望取 $\nu=\nu_{s_0}$，算子 $\mathcal P$ 为第130章归一化算子。考虑小复参数 $t$ 的算子

$$
\mathcal P_t f=\mathcal P(e^{-t\phi} f)
=\frac1{\lambda h}\mathcal L_{s_0+t}(hf).
$$

其解析特征方程为

$$
\mathcal P_t k_t=\zeta(t)k_t,\qquad
k_0=1,\quad \nu(k_t)=1,
$$

其中 $k_t=f_{s_0+t}/h$，$\zeta(t)=\xi(s_0+t)/\lambda$。对实小 $t$，$\zeta(t)=e^{P(s_0+t)-P(s_0)}$。

记 $\bar\phi=\nu(\phi)$、$g=\phi-\bar\phi$。在 $t=0$ 对特征方程求一次导数，得

$$
\mathcal P k'_0-\mathcal P\phi=\zeta'(0)+k'_0.
$$

两端积分，利用 $\nu(k'_0)=0$、$\nu\mathcal P=\nu$，得 $\zeta'(0)=-\bar\phi$，即 $P'(s_0)=-\bar\phi$，与第126章所得公式一致。移项可得

$$
(I-\mathcal P)k'_0=-\mathcal P g.
$$

由于均值零空间上的 Neumann 级数收敛，置

$$
u=\sum_{n\ge1}\mathcal P^n g\in\mathcal B,\qquad \nu(u)=0,
$$

便有 $k'_0=-u$。

再求二阶导数：

$$
\mathcal P k''_0-2\mathcal P(\phi k'_0)+\mathcal P(\phi^2)
=\zeta''(0)+2\zeta'(0)k'_0+k''_0.
$$

取积分时，$k''_0$ 项相消，$k'_0$ 的均值为零，故 $\zeta''(0)=\nu(\phi^2)+2\nu(\phi u)$。再计算对数的二阶导数，得

$$
P''(s_0)=\zeta''(0)-\zeta'(0)^2
=\nu(g^2)+2\sum_{n\ge1}\nu(g\,\mathcal P^n g).
$$

归一化算子满足 $\mathcal P^n((f\circ\sigma^n)v)=f\,\mathcal P^nv$，且 $\nu$ 是其不变概率。故 $\nu(g\,\mathcal P^n g)=\nu(g(g\circ\sigma^n))$。上一章的指数收敛使级数绝对收敛。因此

$$
\boxed{
P''(s_0)=\nu(g^2)+2\sum_{n\ge1}\nu(g(g\circ\sigma^n)).
}
$$

该等式将二阶导数表示为包括全部时间相关项的方差，而非仅为 $\phi$ 的单步方差。相关项可能为正或负，均须计入。

## 131.4 渐近方差与余边界判据

令 $S_n g=\sum_{j=0}^{n-1}g\circ\sigma^j$，由移位不变性和均值零，

$$
\frac1n\nu((S_n g)^2)
=\nu(g^2)+2\sum_{j=1}^{n-1}(1-j/n)\nu(g(g\circ\sigma^j)).
$$

相关级数绝对收敛，所以令 $n\to\infty$ 得

$$
P''(s_0)=\lim_{n\to\infty}\frac1n\operatorname{Var}_\nu(\phi_n)\ge0.
$$

为了判断何时严格正，不仅需要此非负性，还需要消去所有可能的时间相关。利用上一节的 $u=\sum_{n\ge1}\mathcal P^n g$（$g$ 为实值函数，$\mathcal P$ 保持实值，故 $u$ 也为实值），定义

$$
m_0=g+u-u\circ\sigma.
$$

因为 $u=\mathcal P g+\mathcal P u$，且 $\mathcal P(u\circ\sigma)=u$，得到 $\mathcal P m_0=0$。由不变性，$\nu(m_0)=0$。对每个 $j\ge1$，

$$
\nu(m_0(m_0\circ\sigma^j))=\nu(m_0\mathcal P^jm_0)=0.
$$

因此沿动力系统迭代所得各时间项两两正交，有 $\nu((S_n m_0)^2)=n\nu(m_0^2)$。另一方面，

$$
S_n g=S_n m_0-u+u\circ\sigma^n .
$$

余边界项一致有界，且均值为零。由 Cauchy–Schwarz 不等式，两部分和的平方期望之差的绝对值不超过 $4\|u\|_\infty\sqrt{n\nu(m_0^2)}+4\|u\|_\infty^2$，除以 $n$ 后趋零。因此

$$
\boxed{P''(s_0)=\nu(m_0^2).}
$$

若二阶导数为零，则 $m_0=0$ 几乎处处。由于 $m_0$ 连续，且 Gibbs 概率对任意非空开圆柱赋予正质量，故 $m_0$ 在整个 $\Sigma$ 上恒为零。即

$$
\phi-\bar\phi=u\circ\sigma-u .
$$

这样的函数称为连续余边界（coboundary）。代入任意周期词，右侧沿完整周期求和自动抵消：若 $\sigma^n\omega=\omega$，则必有 $\phi_n(\omega)=n\bar\phi$。反之，若 $g=v\circ\sigma-v$ 对某个有界连续实函数 $v$ 成立，则 $S_n g=v\circ\sigma^n-v$，其模至多 $2\|v\|_\infty$。因此 $n^{-1}\operatorname{Var}_\nu(\phi_n)=n^{-1}\nu((S_n g)^2)\le4\|v\|_\infty^2/n\to0$，由渐近方差公式得 $P''(s_0)=0$。

## 131.5 压力的严格正二阶导数及熵谱解析性

在 $p(z)=z^2-c,c\ge3$ 对应的实 Cantor Julia 集上，两个不动点分别为正不动点 $\beta$ 与负不动点 $1-\beta$，其 Lyapunov 指数分别为 $\log(2\beta)$、$\log(2(\beta-1))$（第125章），二者不相等。若 $P''(s_0)=0$，则由上一节的连续余边界判据，两个固定词的势平均均等于 $\bar\phi$，矛盾。因此

$$
\boxed{P''(s)>0\quad\text{对每个 }s\in\mathbb R.}
$$

上述结论强于第126章的严格凸性。由于 $a_s=\chi_{\nu_s}=-P'(s)$ 的导数满足 $-P''(s)<0$，由实解析逆函数定理，内部指数对应的逆参数函数 $s(a)$ 亦实解析。因此第127章维数谱的分子

$$
H(a)=P(s(a))+s(a)a,\qquad a\in(a_-,a_+)
$$

满足 $H'(a)=s(a)$、$H''(a)=-1/P''(s(a))<0$。故条件熵谱在内部实解析且二阶导数严格为负，Lyapunov 维数谱 $D(a)=H(a)/a$ 亦实解析。至于 $D$ 的二阶导数符号，仍须进一步分析；本结论不蕴含 $D(a)$ 在整个内部区间上的严格凹性。

## 习题

<div data-mb-exercise="ch131-ex01">

证明 Lipschitz 范数的 Banach 代数乘积估计及 $z\mapsto\mathcal L_z$ 的解析性，并验证解析隐函数定理中偏微分同构。

</div>
<div data-mb-exercise="ch131-ex02">

证明实参数附近的解析特征值就是 $e^{P(s)}$，从而得到压力实解析性。为何需要特征函数的严格正下界？

</div>
<div data-mb-exercise="ch131-ex03">

对归一化扰动 $\mathcal P_t=\mathcal P(e^{-t\phi}\cdot)$ 的特征方程作两次微分，严格推导压力二阶导数的相关级数。

</div>
<div data-mb-exercise="ch131-ex04">

证明渐近方差等于 $\nu(m_0^2)$，说明若方差为零，为什么得到处处成立的连续余边界，而不只对几乎处处成立。

</div>
<div data-mb-exercise="ch131-ex05">

利用两个固定点的 Lyapunov 指数差证明任意实参数下 $P''>0$，再由逆函数微分推导 $H''(a)=-1/P''(s(a))$。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
