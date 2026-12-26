# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

由命题 1.1，$v_s=1/2+(3/4)4=7/2$，$v_l=1/2-(1/4)4=-1/2$。所以固相通量是 $(1/4)(7/2)=7/8$，液相通量是 $(3/4)(-1/2)=-3/8$。两者相加给出 $4/8=1/2$，与给定的 $U$ 一致。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

配方得 $f(c)=w/4-w(c-1/2)^2$，因此最大点为 $1/2$、最大值为 $w/4$。解 $(c-1/2)^2=1/4-3/16=1/16$ 得 $c=1/4$ 或 $3/4$。这两处的固相速度分别为 $3w/4$ 和 $w/4$，各自乘以相应的浓度后通量才相同。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

$f'(0)=w$，所以所给速度是 $-w/5$。解 $w(1-2c)=-w/5$ 得 $c=3/5$，固相速度为 $w(1-c)=2w/5$。深度向下为正，浓度信号以速率 $w/5$ 向上，颗粒以速率 $2w/5$ 向下。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

新通量为 $f_U(c)=Uc+wc(1-c)$，故其导数为 $U+w(1-2c)$。令 $\zeta=z-Ut$、$C(t,\zeta)=c(t,\zeta+Ut)$，则 $C_t=c_t+Uc_z$，而 $\partial_\zeta f(C)=\partial_z f(c)$。因此 $C_t+\partial_\zeta f(C)=0$ 正是原方程，且初始坐标相同。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

通量 $f(c)=w c(1-c)^2$ 的导数为 $w(1-c)(1-3c)$。它在 $0<c<1/3$ 为正，在 $1/3<c<1$ 为负，因此最大点为 $1/3$，最大值为 $w(1/3)(2/3)^2=4w/27$。二阶导数为 $w(6c-4)$，在 $2/3$ 由负变正。常滑移模型的最大点在 $1/2$，浓度为 $1/3$ 的峰更靠近低浓度端。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

左右通量都是 $4(1/4)(3/4)=3/4$，所以 $\sigma=0$。特征速度分别为 $4(1-2/4)=2$ 和 $4(1-6/4)=-2$。由于通量严格凹且 $c_L<c_R$，定理 2.2 给出熵条件成立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

交换后仍有 $\sigma=0$。在 $k=1/2$，$f(k)=1$，左状态 $3/4>k$ 给 $Q_L=3/4-1=-1/4$，右状态 $1/4<k$ 给 $Q_R=1-3/4=1/4$。两边的 $\eta_k$ 都是 $1/4$，故
$$
[Q_k]-\sigma[\eta_k]=1/2>0.
$$
守恒式仍成立，但熵不等式要求系数非正，因此排除这个阶跃。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

两条扇形边的速度分别为 $2(1-8/5)=-6/5$ 和 $2(1-2/5)=6/5$。在 $t=2$，其位置分别为 $-12/5$ 和 $12/5$。$z=0$ 与 $z=2$ 都在扇内，所以公式给出的浓度分别是 $1/2$ 和 $\tfrac12(1-2/(2\cdot2))=1/4$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

记 $f_L=4/25,f_R=6/25$，于是 $\sigma=(2/25)/(2/5)=1/5$。$k=2/5$ 是两浓度的中点，故割线值为 $5/25$，而 $f(k)=6/25$，给出 $2[\ell(k)-f(k)]=-2/25$。直接算熵通量有 $Q_L=-(4/25-6/25)=2/25$ 和 $Q_R=6/25-6/25=0$。此外两侧的 $\eta_k$ 都为 $1/5$，所以原定义同样给出 $-2/25$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

对可微凹函数，弦的一端向另一端的切线给出上界。具体地，若 $x<y$，凹性推出
$$
f(y)\le f(x)+f'(x)(y-x),\qquad
f(x)\le f(y)+f'(y)(x-y).
$$
例如第一式从 $\big[f(x+t(y-x))-f(x)\big]/t\ge f(y)-f(x)$ 令 $t\downarrow0$ 得到，第二式从另一端得到。如果第一式取等，严格凹性使中间一点严格高过这条切线，与同一端点切线给出的上界矛盾。第二式取等也同理矛盾。整理两个严格不等式得到 $f'(c_R)<\sigma<f'(c_L)$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

顶界面速度为 $2(1-2/5)=6/5$，底界面速度为 $-2\cdot2/5=-4/5$。相遇时间 $H/w=5/2$，深度 $z_*=(6/5)(5/2)=3$。$t=1$ 时两界面分别在 $6/5$ 和 $5-4/5=21/5$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

$t=1$ 时顶界面在 $4(3/4)=3$，底界面在 $8-4(1/4)=7$。固相体积以单位截面积计为
$$
0\cdot3+(1/4)(7-3)+1\cdot(8-7)=2 .
$$
最终浓相厚度为 $8(1/4)=2$，其浓度为 $1$，所以固相体积仍为 $2$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

设两个速率大小为 $\alpha,\beta>0$。守恒给出 $\alpha c_0=\beta(1-c_0)=f(c_0)$，于是 $c_0=\beta/(\alpha+\beta)=1/4$，$f(c_0)=3/8$。相向速率为 $2$，相遇时间是 $10/2=5$，深度为 $(3/2)5=15/2$。数据只确定 $f(1/4)=3/8$，端点值另由闭柱条件给出。例如 $f(c)=2c(1-c)$ 满足条件；把它改成 $2c(1-c)+\varepsilon c(1-c)(c-1/4)$，在足够小的非零 $\varepsilon$ 下仍严格凹且满足三个点的约束，给出不同的函数。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

两端的通量为 $f(3/4)=3w/64$ 与 $f(1)=0$，故 $\sigma=(0-3w/64)/(1/4)=-3w/16$。中点 $7/8$ 的割线值为 $3w/128$，而 $f(7/8)=7w/512$。因此
$$
2[\ell(7/8)-f(7/8)]=2(12-7)w/512=5w/256>0 .
$$
这个跳跃违反熵条件。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

直接求二阶导数得
$$
f''(c)=w[-2+\tfrac12(2-12c+12c^2)] .
$$
因为 $2-12c+12c^2=2-12c(1-c)\le2$，所以 $f''(c)\le-w<0$。用 3.3 节的公式，并约去正因子 $c_0(1-c_0)$，得到
$$
t_*=\frac{H}{w[1+\tfrac12 c_0(1-c_0)]}.
$$
分母在 $c_0=1/2$ 时最大，因此这时相遇最快，时间为 $8H/(9w)$。

</div>
