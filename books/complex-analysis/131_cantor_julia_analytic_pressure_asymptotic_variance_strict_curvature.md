# 第一百三十一章 Cantor Julia 解析压力、渐近方差及严格正曲率

第126章已经证明压力 $P(s)$ 严格凸和一阶可微，但严格凸函数的二阶导数可以在一些点等于零，也不能凭严格凸性断言实解析。上一章通过归一化转移算子的耦合谱隙补上了更强的结构。本章以复 Banach 空间中的解析扰动证明压力在每个实参数附近解析，并将二阶导数辨认为 Lyapunov 和的渐近方差。最后利用零方差对应的连续余边界关系，在本二次 Cantor Julia 系统中证明压力二阶导数处处严格正。

## 131.1 解析算子族与首特征值扰动

固定任意实参数 $s_0$。沿用上一章的 Lipschitz Banach 空间 $\mathcal B$、转移算子 $\mathcal L_{s_0}$、首特征值 $\lambda=e^{P(s_0)}$、正特征函数 $h$ 与归一化算子 $\mathcal P$，其唯一不变概率为 $\nu=\nu_{s_0}$。定义有界线性泛函

$$
\ell(f)=\int f/h\,d\nu.
$$

因为 $\ell(h)=1$，并且 $\mathcal L_{s_0}f=\lambda h\mathcal P(f/h)$，所以 $\ell(\mathcal L_{s_0}f)=\lambda\ell(f)$。上一章的谱隙保证 $\lambda I-\mathcal L_{s_0}$ 在闭子空间 $\ker\ell$ 上可逆：通过乘 $h$ 共轭至 $\lambda(I-\mathcal P)$ 在 $\nu$ 均值零的子空间上的作用，那里 $\sum_{n\ge0}\mathcal P^n$ 在算子范数收敛，给出其逆。

对复参数 $z$，定义

$$
\mathcal L_z f(\omega)=\sum_i e^{-z\phi(i\omega)}f(i\omega).
$$

$\mathcal B$ 是 Banach 代数，因为 $\|fg\|_{\mathcal B}\le\|f\|_{\mathcal B}\|g\|_{\mathcal B}$。指数级数 $\sum_{j\ge0}(-z\phi)^j/j!$ 在其范数下局部一致绝对收敛，因此 $z\mapsto\mathcal L_z$ 是整个复平面上的解析有界算子族。

这里明确使用标准的复 Banach 空间解析隐函数定理：若解析映射对待解变量的偏 Fréchet 微分是有界线性同构，则在该点附近存在唯一解析解分支。考虑

$$
\mathcal G(z,f,\xi)=(\mathcal L_z f-\xi f,\ell(f)-1)
\in\mathcal B\times\mathbb C .
$$

在 $(s_0,h,\lambda)$ 它为零，而对 $(f,\xi)$ 的偏微分为

$$
(u,b)\longmapsto((\mathcal L_{s_0}-\lambda I)u-bh,\ell(u)).
$$

验证其为同构：给定 $(v,c)$，取 $\ell$ 得必须 $b=-\ell(v)$，并将 $u=ch+u_0$、$u_0\in\ker\ell$ 代入，得到

$$
(\mathcal L_{s_0}-\lambda I)u_0=v-\ell(v)h .
$$

右侧属于 $\ker\ell$，由上节逆存在且有界，得到唯一 $u_0$。所以隐函数定理适用，存在解析的 $\xi(z),f_z$，满足 $\xi(s_0)=\lambda,f_{s_0}=h$ 与

$$
\mathcal L_z f_z=\xi(z)f_z,\qquad \ell(f_z)=1.
$$

## 131.2 压力的实解析性

对于充分靠近 $s_0$ 的实数 $s$，$\mathcal L_s$、$\ell$ 都对复共轭相容。解析解的局部唯一性说明 $(\overline{f_s},\overline{\xi(s)})=(f_s,\xi(s))$，故两者均为实值。又由连续性与 $h$ 的正下界，$f_s$ 在整个 $\Sigma$ 上严格正，$\xi(s)>0$。

由比较 $f_s$ 的上、下界，存在 $c_s,C_s>0$ 使 $c_s f_s\le1\le C_s f_s$（常数与 $\omega,n$ 无关）。因 $\mathcal L_s$ 为正算子，

$$
c_s\xi(s)^n f_s\le\mathcal L_s^n1\le C_s\xi(s)^n f_s.
$$

另一方面第130章由几何压力给 $\mathcal L_s^n1\asymp e^{nP(s)}$，所以取 $n$ 次对数并令 $n\to\infty$ 即 $\xi(s)=e^{P(s)}$。故 $P(s)=\log\xi(s)$ 在 $s_0$ 附近实解析。由于 $s_0$ 任意，得到

$$
\boxed{P\text{ 在 }\mathbb R\text{ 上实解析}.}
$$

这个证明不仅将压力视为凸函数的最大值，还利用谱隙保证首特征对的解析分支。以下可以合法地对特征方程作二阶求导。

## 131.3 压力二阶导数的相关级数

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

积分并利用 $\nu(k'_0)=0$、$\nu\mathcal P=\nu$，得 $\zeta'(0)=-\bar\phi$，即 $P'(s_0)=-\bar\phi$，与第126章相符。移项得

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

积分时 $k''_0$ 抵消，$k'_0$ 的均值为零，因此 $\zeta''(0)=\nu(\phi^2)+2\nu(\phi u)$。再取对数的二阶导数，就得到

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

这个等式表示所有时间相关的平方波动，而不只是 $\phi$ 的单步方差；相关项有可能为正或负，不能忽略。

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

为了判断何时严格正，不仅需要此非负性，还需要消去所有可能的时间相关。利用上一节的 $u=\sum_{n\ge1}\mathcal P^n g$，定义

$$
m_0=g+u-u\circ\sigma.
$$

因为 $u=\mathcal P g+\mathcal P u$，且 $\mathcal P(u\circ\sigma)=u$，得到 $\mathcal P m_0=0$。由不变性，$\nu(m_0)=0$。对每个 $j\ge1$，

$$
\nu(m_0(m_0\circ\sigma^j))=\nu(m_0\mathcal P^jm_0)=0.
$$

因此其沿动力系统的时间项两两正交，有 $\nu((S_n m_0)^2)=n\nu(m_0^2)$。另一方面

$$
S_n g=S_n m_0-u+u\circ\sigma^n .
$$

余边界项一致有界，且均值为零。由 Cauchy–Schwarz，比较两和式的平方期望，差不超过 $4\|u\|_\infty\sqrt{n\nu(m_0^2)}+4\|u\|_\infty^2$，除以 $n$ 趋零。于是

$$
\boxed{P''(s_0)=\nu(m_0^2).}
$$

如果二阶导数为零，则 $m_0=0$ 几乎处处。因为 $m_0$ 连续，且 Gibbs 概率对每个非空开圆柱给正质量，故 $m_0$ 在整个 $\Sigma$ 恒等于零。也即

$$
\phi-\bar\phi=u\circ\sigma-u .
$$

这样的函数称为连续余边界（coboundary）。代入任意周期词，右侧沿完整周期求和自动抵消：若 $\sigma^n\omega=\omega$，则必有 $\phi_n(\omega)=n\bar\phi$。反之若存在有界连续余边界表示，Birkhoff 中心和始终有界，渐近方差必为零。

## 131.5 本 Cantor Julia 系统的严格正曲率

在 $p(z)=z^2-c,c\ge3$ 的实 Cantor Julia 集中，两个固定点分别为正固定点 $\beta$ 与负固定点 $1-\beta$，其 Lyapunov 指数分别为 $\log(2\beta)$、$\log(2(\beta-1))$（第125章）。二者明显不等。若 $P''(s_0)=0$，由上一节的连续余边界判据，两个固定词的势平均都必须等于同一个 $\bar\phi$，矛盾。因此

$$
\boxed{P''(s)>0\quad\text{对每个 }s\in\mathbb R.}
$$

这比第126章的严格凸性更强。结合上一节，$a_s=\chi_{\nu_s}=-P'(s)$ 的导数为 $-P''(s)<0$，所以内部逆参数函数 $s(a)$ 也实解析。于是第127章维数谱的分子

$$
H(a)=P(s(a))+s(a)a,\qquad a\in(a_-,a_+)
$$

满足 $H'(a)=s(a)$、$H''(a)=-1/P''(s(a))<0$。因此条件熵谱在内部实解析且具有严格负曲率，Lyapunov 维数 $D(a)=H(a)/a$ 也实解析。对 $D$ 的二阶导数需要另外分析；本结论并未声称 $D(a)$ 自身必在整个内部区间严格凹。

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
