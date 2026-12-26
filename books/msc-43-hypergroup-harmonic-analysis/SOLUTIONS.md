# 习题解答

## 第一章　共轭类上怎样保留乘法的概率

<div data-mb-solution="hypergroup-01-01-answer" data-mb-for="hypergroup-01-01">

**1.1** 对 $x\in D$，第二因子必须恰为 $x^{-1}$ 才会得到单位元。两个类大小均为 $|D|$，因子对等概率，故所求质量为 $|D|/|D|^2=1/|D|$。若群交换，每个类都只含一个元素。在 $D=\{g\}$ 时，两个因子分别必为 $g,g^{-1}$，因此卷积的全部质量落在单位类 $\{e\}$。

</div>

<div data-mb-solution="hypergroup-01-02-answer" data-mb-for="hypergroup-01-02">

**1.2** 由双线性和卷积表，

$$
\delta_T\star(\delta_E+\delta_T)/2
=\tfrac12\delta_T+\tfrac12(\tfrac13\delta_E+\tfrac23\delta_C)
=\tfrac16\delta_E+\tfrac12\delta_T+\tfrac13\delta_C .
$$

这正是 Haar 概率 $\omega$。

</div>

<div data-mb-solution="hypergroup-01-03-answer" data-mb-for="hypergroup-01-03">

**1.3** 从 $E$ 与 $C$ 相乘必进 $C$，从 $C$ 与 $C$ 相乘只可能进 $E,C$，因此换位类从未得到质量。令 $p_n$ 为 $n$ 步后单位类质量。由卷积表有 $p_{n+1}=(1-p_n)/2$，$p_0=1$。移去这个递推的固定值 $1/3$，得到 $p_{n+1}-1/3=-(p_n-1/3)/2$，故

$$
p_n=\tfrac13+\tfrac23(-1/2)^n .
$$

</div>

<div data-mb-solution="hypergroup-01-04-answer" data-mb-for="hypergroup-01-04">

**1.4** 因 $f$ 仅在 $C$ 取一，三个内积为 $\omega(\{C\})\chi_j(C)$，依次为 $1/3,1/3,-1/6$。除以相应范数平方 $1,1,1/4$，得

$$
f=\tfrac13\chi_0+\tfrac13\chi_1-\tfrac23\chi_2 .
$$

在 $E$ 读到 $1/3+1/3-2/3=0$，在 $T$ 读到 $1/3-1/3=0$，在 $C$ 读到 $1/3+1/3+1/3=1$，因此恢复原函数。

</div>

<div data-mb-solution="hypergroup-01-05-answer" data-mb-for="hypergroup-01-05">

**1.5** 三个变换值为 $(1,0,1/2)$，于是 $\widehat{\eta^{\star n}}=(1,0,2^{-n})$ 对 $n\ge1$ 成立。按正交基展开，密度为 $f_n=1+4\cdot2^{-n}\chi_2$。又有

$$
\sum_D|\chi_2(D)|\omega(\{D\})=\tfrac16+\tfrac12\cdot\tfrac13=\tfrac13 .
$$

因此

$$
d_{\mathrm{TV}}(\eta^{\star n},\omega)
=\tfrac12\int |f_n-1|\,d\omega=\tfrac23\,2^{-n}.
$$

</div>

## 第二章　平面上相加以后只看半径

<div data-mb-solution="hypergroup-02-01-answer" data-mb-for="hypergroup-02-01">

**2.1** 同半径相加得到 $V=2r|\cos(\theta/2)|$。当 $\theta$ 均匀取自 $[0,2\pi)$，$\theta/2$ 在 $[0,\pi)$ 均匀。$V\le r$ 恰当 $|\cos(\theta/2)|\le1/2$，对应 $[\pi/3,2\pi/3]$ 的区间，概率为 $1/3$。$V=0$ 只在 $\theta/2=\pi/2$ 时发生，概率为零。由单位性质，$\delta_0\star\delta_r=\delta_r$。

</div>

<div data-mb-solution="hypergroup-02-02-answer" data-mb-for="hypergroup-02-02">

**2.2** 记 $A=r^2+s^2$。因 $V^2=A+2rs\cos\theta$，而均匀圆周角满足 $\mathbb E\cos\theta=0$、$\mathbb E\cos^2\theta=1/2$，所以

$$
\mathbb E[V^2]=A,\qquad
\mathbb E[V^4]=A^2+4r^2s^2/2=(r^2+s^2)^2+2r^2s^2.
$$

有一个半径为零时，同样给出退化为单点分布的矩。

</div>

<div data-mb-solution="hypergroup-02-03-answer" data-mb-for="hypergroup-02-03">

**2.3** 取 $r=2$、$s=1$，支撑为 $[1,3]$，开区间上的密度是

$$
\frac{2v}{\pi\sqrt{(9-v^2)(v^2-1)}}.
$$

代换 $z=(v^2-5)/4$ 有 $(9-v^2)(v^2-1)=16(1-z^2)$、$dz=(v/2)\,dv$。积分变成 $\int_{-1}^1 dz/(\pi\sqrt{1-z^2})=1$，两端无额外原子。

</div>

<div data-mb-solution="hypergroup-02-04-answer" data-mb-for="hypergroup-02-04">

**2.4** $T_s f(r)$ 是两支指定长度的随机向量相加后，长度不超过 $a$ 的概率。由命题 2.2，

$$
\int_0^\infty T_s f(r)r\,dr=\int_0^a r\,dr=\tfrac12 a^2 .
$$

若 $r>s+a$，支撑区间的下端点 $r-s$ 严格大于 $a$，所以概率为零。

</div>

<div data-mb-solution="hypergroup-02-05-answer" data-mb-for="hypergroup-02-05">

**2.5** 用相差 $\pi$ 的角度配对，圆周平均可改成 $\cos(\lambda v\cos\theta)$ 的平均。由余弦展开

$$
\cos(\lambda v\cos\theta)
=1-\tfrac12\lambda^2 v^2\cos^2\theta+O(\lambda^4),
$$

其中固定 $v$ 的有界范围时余项一致。平均 $\cos^2\theta$ 等于 $1/2$，从而得到所示展开。由于 $V$ 在 $[|r-s|,r+s]$ 内，左端 $\mathbb E\chi_\lambda(V)$ 的二次项为 $-\lambda^2\mathbb E[V^2]/4$。右端 $\chi_\lambda(r)\chi_\lambda(s)$ 的二次项为 $-\lambda^2(r^2+s^2)/4$。两者相等，比较二次项即得 $\mathbb E[V^2]=r^2+s^2$。

</div>
