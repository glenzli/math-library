# 习题解答

## 第一章　用正项级数计算靠近原点的一段积分

<div data-mb-solution="sol-igamma-01-endpoints" data-mb-for="igamma-01-endpoints">

**1.1** 下积分在 $x=0$ 的积分区间为空，所以 $\gamma(a,0)=0$。而上积分此时为整个正半轴上的积分，故 $\Gamma(a,0)=\Gamma(a)$。若 $a=1$，逐段直接积分，

$$
\gamma(1,x)=\int_0^x e^{-t}\,dt=1-e^{-x},\qquad
\Gamma(1,x)=\int_x^\infty e^{-t}\,dt=e^{-x}.
$$

两者和为一，正是 $\Gamma(1)$。

</div>

<div data-mb-solution="sol-igamma-01-computable-lower-bracket" data-mb-for="igamma-01-computable-lower-bracket">

**1.2** 对 $a=2,x=1$，有 $b_0=1/2,b_1=1/6,b_2=1/24$。取 $N=1$，则 $S_1=2/3$，从第一项余项往后的相邻比值不超过 $r_1=1/(2+1+2)=1/5$。因此

$$
e^{-1}\frac23\le\gamma(2,1)
\le e^{-1}\left(\frac23+\frac{5}{96}\right).
$$

直接分部积分给 $\int_0^1 t e^{-t}\,dt=[-t e^{-t}]_0^1+\int_0^1e^{-t}\,dt=1-2e^{-1}$。

</div>

<div data-mb-solution="sol-igamma-01-small-x" data-mb-for="igamma-01-small-x">

**1.3** 在 $0<t\le x$ 上，$e^{-x}\le e^{-t}\le1$。乘 $t^{a-1}$ 积分，得到

$$
e^{-x}\frac{x^a}{a}\le\gamma(a,x)\le\frac{x^a}{a}.
$$

左右除以 $x^a/a$ 后，令 $x\downarrow0$ 用夹逼即得极限一。由定理 1.1，$e^x x^{-a}\gamma(a,x)=\sum_{n\ge0} x^n/(a)_{n+1}$。当 $x>0$ 增大时每项不减，且第 $1$ 项严格增加，所以总和严格递增。

</div>

<div data-mb-solution="sol-igamma-01-shift-parameter" data-mb-for="igamma-01-shift-parameter">

**1.4** 对 $\int_0^x t^a e^{-t}\,dt$ 作分部积分。因为 $a>0$，零端的 $t^a e^{-t}$ 趋零，所以

$$
\gamma(a+1,x)=-x^a e^{-x}+a\int_0^x t^{a-1}e^{-t}\,dt
=a\gamma(a,x)-x^a e^{-x}.
$$

由习题 1.3，$a\gamma(a,x)/(x^a e^{-x})$ 介于 $1$ 和 $e^x$ 之间，趋于一。因而递推右边的两个正量彼此接近，结果来自它们的差。定理 1.1 对参数 $a+1$ 的公式从第一项起就构造这个较小的积分，每项都为正，也可以直接控制剩余各项。

</div>

<div data-mb-solution="sol-igamma-01-ratio-termination" data-mb-for="igamma-01-ratio-termination">

**1.5** 若 $a+N+2\ge2x$，则 $r_N=x/(a+N+2)\le1/2$，所以 $b_{N+1}/(1-r_N)\le2b_{N+1}$。带入 $a=1/2,x=2$，得 $N+5/2\ge4$，最小非负整数 $N$ 是 $2$。第一项余项是

$$
b_3=\frac{2^3}{(1/2)(3/2)(5/2)(7/2)}=\frac{128}{105},
$$

对应的归一化余项上界为 $256/105$。若需要更窄的包含区间，可以继续累加正项，使用新的 $2 b_{N+1}$ 或原来的几何界。

</div>

## 第二章　上端尾积分怎样给出可核对的误差

<div data-mb-solution="sol-igamma-02-integer-tail" data-mb-for="igamma-02-integer-tail">

**2.1** $\Gamma(1,x)=e^{-x}$ 给出 $m=1$。若式子对 $m$ 已成立，则一次分部积分得到

$$
\Gamma(m+1,x)=x^m e^{-x}+m\Gamma(m,x)
=m!e^{-x}\left(\frac{x^m}{m!}+\sum_{k=0}^{m-1}\frac{x^k}{k!}\right).
$$

归纳完成。特别地，$\Gamma(4,x)=e^{-x}(x^3+3x^2+6x+6)$。

</div>

<div data-mb-solution="sol-igamma-02-half-order-brackets" data-mb-for="igamma-02-half-order-brackets">

**2.2** 对 $a=1/2$，前几个系数是 $c_0=1,c_1=-1/2,c_2=3/4,c_3=-15/8$。记 $R=\Gamma(1/2,4)/(4^{-1/2}e^{-4})$。当 $N=2$，部分和为 $7/8$，余项非负且不超过 $(3/4)/4^2=3/64$。因此

$$
\frac78\le R\le\frac{59}{64}.
$$

当 $N=3$，部分和就是 $59/64$，而余项非正、绝对值至多 $(15/8)/4^3=15/512$，所以

$$
\frac{457}{512}\le R\le\frac{472}{512}.
$$

第二个区间宽度 $15/512$，小于第一个区间的 $24/512$。

</div>

<div data-mb-solution="sol-igamma-02-positive-first-correction" data-mb-for="igamma-02-positive-first-correction">

**2.3** 记 $R=\Gamma(3/2,2)/(2^{1/2}e^{-2})$。用 $N=1$ 时部分和为 $1$，$c_1=1/2>0$，余项至多 $(1/2)/2=1/4$，故 $R\in[1,5/4]$。用 $N=2$ 时部分和为 $5/4$，$c_2=(1/2)(-1/2)=-1/4$，余项非正且绝对值至多 $(1/4)/4=1/16$，故 $R\in[19/16,5/4]$。

</div>

<div data-mb-solution="sol-igamma-02-direct-cutoff-check" data-mb-for="igamma-02-direct-cutoff-check">

**2.4** 这里 $f(t)=te^{-t}$，$f''(t)=(t-2)e^{-t}$，对 $t\in[1,4]$ 有 $|t-2|\le2$，故 $|f''(t)|\le2e^{-1}$。令 $Q_m$ 为 $[1,4]$ 上中点求积，则有限部分的误差至多 $2 e^{-1}\cdot3^3/(24m^2)=9/(4 e m^2)$。$L=4$ 满足尾部条件，故尾部在 $0$ 与 $8e^{-4}$ 之间。因此

$$
Q_m-\frac{9}{4 e m^2}\le\Gamma(2,1)
\le Q_m+\frac{9}{4 e m^2}+8e^{-4}.
$$

习题 2.1 的整数公式给出完整精确值 $\Gamma(2,1)=2e^{-1}$，它应落在上述区间内。

</div>

<div data-mb-solution="sol-igamma-02-best-omitted-term" data-mb-for="igamma-02-best-omitted-term">

**2.5** 记 $R_N=|c_N(1/2)|/x^N$。相邻比值为 $R_{N+1}/R_N=(N+1/2)/x$。当 $x=7$，在 $1\le N\le6$ 时比值小于一，从 $N=7$ 开始比值大于一。因此从 $N=1$ 到 $7$ 递减，之后递增，最小值在 $N=7$ 取得。对任意固定的 $x>0$，比值随 $N$ 无界增大，最终至少为二，所以再不断增加项数会使余项界严格增大并发散。取项数要看被省略项的界，而不能只靠项数多少。

</div>
