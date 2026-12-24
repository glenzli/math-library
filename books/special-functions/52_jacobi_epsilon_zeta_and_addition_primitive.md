# 第五十二章　Jacobi epsilon、zeta 函数与加法修正

上一章的三元椭圆函数在实轴上周期变化，而沿这些周期函数积分，往往得到一个线性增长部分与一个真正周期部分的叠加。为了理解这样的积分怎样随自变量相加而变化，本章先提取第二类椭圆积分在振幅坐标中的线性漂移，再证明剩余的 Jacobi zeta 函数具有一个不含额外积分的精确加法修正式。

## 52.1 把第二类积分移到振幅坐标

固定 $0\le m<1$，沿用 [第五十章](50_jacobi_elliptic_amplitude_real_periods_and_limits.md) 的 $s,c,d$ 记号，代表 $\operatorname{sn},\operatorname{cn},\operatorname{dn}$；记两种完全椭圆积分为 $K=K(m),E=E(m)$。定义

$$
\mathcal E(u)=\int_0^{\operatorname{am}(u)}\sqrt{1-m\sin^2\theta}\,d\theta.
$$

由振幅的导数 $d(u)$，立即得

$$
\mathcal E'(u)=d(u)^2,\qquad
\mathcal E(u)=\int_0^u d(t)^2\,dt.
$$

左式称 Jacobi epsilon 函数；它与角度变量的不完全第二类积分相关，但当前的自变量是 $u$，不是振幅本身。由于 $d$ 是偶函数，$\mathcal E$ 为奇函数。由 $\operatorname{am}(K)=\pi/2$，有 $\mathcal E(K)=E$；另外 $d(u)^2$ 以 $2K$ 为周期，并关于 $K$ 对称，所以

$$
\mathcal E(u+2K)=\mathcal E(u)+2E.
$$

于是减去一周期的平均斜率，得到 Jacobi zeta 函数

$$
Z(u)=\mathcal E(u)-\frac EKu.
$$

它是奇的且以 $2K$ 为周期的函数，$Z(0)=Z(K)=0$，有 $Z'(u)=d(u)^2-E/K$。

## 52.2 真实周期部分的形状

当 $0<m<1$，在 $0<u<K$，$s,c,d$ 均正，且 $d'=-msc<0$，所以 $d(u)^2$ 从一严格下降到 $1-m$。该区间平均值恰为 $E/K$，因而 $1-m<E/K<1$。存在唯一 $v_*\in(0,K)$ 满足 $d(v_*)^2=E/K$，$Z'$ 在此前严格为正、此后严格为负。

既然两端 $Z(0)=Z(K)=0$，便有 $Z(u)>0$ 对 $0<u<K$ 成立，$v_*$ 是该半周期内唯一最大值的位置。由奇性及周期性也得 $Z(2K-u)=-Z(u)$。当 $m=0$，$d=1,E=K=\pi/2$，$Z$ 恒等于零，此时没有前面所述的唯一内部最大点。

虽然记号同样使用 zeta，这个函数不同于 Riemann zeta 函数（后者涉及整数幂级数）。名字的相似并不意味着两个对象拥有相同定义。

## 52.3 加法公式可从 Jacobi 守恒式直接推出

固定实 $u,v$，记 $s=s(u)$、$a=s(v)$、$S=s(u+v)$，并以 $c,d$ 及 $C,D$ 分别表示 $u$、$u+v$ 处的另外两个函数值。应用 [第五十一章](51_jacobi_elliptic_addition_and_quarter_periods.md) 的 $\operatorname{sn}$ 加法公式于 $(u+v)-u$，得

$$
a=\frac{S c d-s C D}{1-ms^2 S^2}.
$$

由 $s^2+c^2=1,d^2+ms^2=1$ 与同样的 $S,C,D$ 关系，直接整理可得

$$
\begin{aligned}
a(cdS+sCD)
&=\frac{S^2(1-s^2)(1-ms^2)-s^2(1-S^2)(1-mS^2)}
{1-ms^2S^2}\\
&=S^2-s^2.
\end{aligned}
$$

分母在实轴严格正，此处消去因子合法。现在考虑

$$
R(u)=Z(u+v)-Z(u)-Z(v)+m s(u)s(v)s(u+v).
$$

对 $u$ 求导，由 $Z'=1-ms^2-E/K$ 和 $s'=cd$，

$$
R'(u)=-m(S^2-s^2)+ma(cdS+sCD)=0.
$$

在 $u=0$，$Z(0)=0,s(0)=0$，故 $R(0)=0$。于是得到 Jacobi zeta 加法公式

$$
Z(u+v)=Z(u)+Z(v)-m s(u)s(v)s(u+v).
$$

注意这不是通常的函数可加性：最后一项恰好记录了原三元函数的非线性耦合。

## 52.4 一个周期的原函数

定义归一化原函数

$$
L(u)=\int_0^u Z(t)\,dt.
$$

因 $Z$ 为奇函数，$L$ 为偶函数。并且 $Z$ 在一个周期的积分为零（例如在 $[-K,K]$ 用奇性），因此 $L(u+2K)=L(u)$。它与下一章的第三类椭圆积分直接相接，因为加法公式的两个对称平移相减，再对 $u$ 积分，可以把含新分母的积分化为这个周期原函数之差。

## 52.5 习题

<div data-mb-exercise="ch52-ex01">

从振幅的反函数导数出发证明 $\mathcal E'=d^2$，并推导 $\mathcal E(u+2K)-\mathcal E(u)=2E$。

</div>

<div data-mb-exercise="ch52-ex02">

对 $0<m<1$，说明 $E/K$ 严格位于 $1-m$ 与一之间，并证明 $Z$ 在 $(0,K)$ 严格为正且具有唯一最大点。

</div>

<div data-mb-exercise="ch52-ex03">

独立展开 52.3 的分子以验证 $a(cdS+sCD)=S^2-s^2$，特别说明为何分母不可能为零。

</div>

<div data-mb-exercise="ch52-ex04">

由 zeta 加法公式取 $v=K$，得到 $Z(u+K)$ 关于 $Z(u),s(u),c(u),d(u)$ 的简单表达式。

</div>

<div data-mb-exercise="ch52-ex05">

证明 $L(u)$ 为偶函数且以 $2K$ 为周期，并由此证明任意实 $v$ 有 $L(K+v)=L(K-v)$。

</div>

[本章习题解答](SOLUTIONS.md#第五十二章)
