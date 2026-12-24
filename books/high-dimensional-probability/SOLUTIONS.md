# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 记 $S=\sum_i G_i^2$，则 $Q=\sigma^2S$。当 $\sigma>0$ 时，在命题 1.3 中把参数换成 $\sigma^2t$，得到
$$
M_Q(t)=
\begin{cases}
(1-2\sigma^2t)^{-d/2},&t<1/(2\sigma^2),\\
+\infty,&t\ge 1/(2\sigma^2).
\end{cases}
$$
由于可以将尾事件中的不等式除以正数 $\sigma^2$，命题 1.4 给出
$$
\begin{aligned}
\Pr\bigl(Q\ge (1+\varepsilon)d\sigma^2\bigr)
&=\Pr\bigl(S\ge (1+\varepsilon)d\bigr)\le e^{-dI(1+\varepsilon)},\\
\Pr\bigl(Q\le (1-\varepsilon)d\sigma^2\bigr)
&=\Pr\bigl(S\le (1-\varepsilon)d\bigr)\le e^{-dI(1-\varepsilon)}.
\end{aligned}
$$
当 $\sigma=0$ 时，$Q$ 恒为零，故 $M_Q(t)=1$ 对所有实数 $t$ 成立。此时参照值 $d\sigma^2$ 为零，相对误差没有定义。如果仍照字面使用题中带等号的两个事件，它们都变成必然事件，而不是偏离事件。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 沿用 1.1 节的 $p'(x)=-xp(x)$。先在有限区间上分部积分，再用 $x^3p(x)$ 在两端趋于零，得
$$
\mathbb E G_i^4=-\int_{\mathbb R}x^3p'(x)\,dx
=3\int_{\mathbb R}x^2p(x)\,dx=3.
$$
由 $\mathbb E G_i^2=1$ 得 $\operatorname{Var}(G_i^2)=3-1=2$。对 $i\ne j$，独立性给出 $\mathbb E(G_i^2G_j^2)=\mathbb E G_i^2\,\mathbb E G_j^2$，所以交叉协方差都为零。于是 $\operatorname{Var}(S)=2d$。

对 $W=(S-d)^2$ 用式（1.1），取门槛 $b=\varepsilon^2d^2$，得到
$$
\Pr(|S-d|\ge\varepsilon d)
=\Pr\bigl((S-d)^2\ge \varepsilon^2d^2\bigr)
\le \frac{2}{d\varepsilon^2}.
$$
代入 $d=100$、$\varepsilon=1/2$，右侧为 $0.08$。例题 1.5 相加控制的是同一个事件，给出的上界小于 $0.009$。方差法已经能看到固定相对误差下的集中，但这里得到的上界只按 $1/d$ 下降。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 对命题 1.4 中的 $I$ 求导，并用 $I(1)=0$，得到
$$
I(1+\varepsilon)=\frac12\int_0^\varepsilon \frac{v}{1+v}\,dv,\qquad
I(1-\varepsilon)=\frac12\int_0^\varepsilon \frac{v}{1-v}\,dv.
$$
在 $0\le v\le\varepsilon<1$ 上，$v/(1+v)\ge v/2$，而 $v/(1-v)\ge v$。积分给出
$$
I(1+\varepsilon)\ge\frac{\varepsilon^2}{8},\qquad
I(1-\varepsilon)\ge\frac{\varepsilon^2}{4}.
$$
把命题 1.4 中的两条尾界相加，得到所求的 $2e^{-d\varepsilon^2/8}$。

当 $\varepsilon=1/5$ 时，要求的是 $2e^{-d/200}\le 1/100$，即 $d\ge 200\log 200$。因此根据这个上界，最小的整数维数为 $\lceil 200\log 200\rceil=1060$。这并不排除实际概率在更低维数就已达到要求。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 对 $r>0$，命题 1.4 后证明的 $r-1-\log r\ge0$ 给出
$$
I(r^2)
=\frac12(r-1)^2+(r-1-\log r)
\ge\frac12(r-1)^2.
$$
在上尾取 $r_+=1+u/\sqrt d>1$。事件 $R\ge\sqrt d+u$ 等价于 $S\ge dr_+^2$。命题 1.4 及上式给出
$$
\Pr(R\ge\sqrt d+u)\le e^{-dI(r_+^2)}\le e^{-u^2/2}.
$$
若 $0<u<\sqrt d$，则 $r_-=1-u/\sqrt d$ 在 $(0,1)$ 内，事件 $R\le\sqrt d-u$ 等价于 $S\le dr_-^2$。用命题 1.4 的下尾界，同样得到 $e^{-u^2/2}$。若 $u>\sqrt d$，下尾事件为空；若 $u=\sqrt d$，下尾事件是 $R=0$，其概率由命题 1.4 的零门槛情形知为零。合并两尾即得结论。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由题中给出的正态线性组合性质，$Y_i=(Z_0+Z_i)/\sqrt2$ 的均值为零、方差为 $1$，且服从正态分布。对 $i\ne j$，展开 $\mathbb E(Y_iY_j)$，独立的零均值变量之间的乘积项期望为零，只剩 $\mathbb E Z_0^2/2=1/2$。因此不同坐标确实相关。任取非零 $b\in\mathbb R^d$，
$$
\sum_{i=1}^d b_iY_i
=\frac{1}{\sqrt2}\left(\left(\sum_{i=1}^d b_i\right)Z_0+
\sum_{i=1}^d b_iZ_i\right),
$$
故这个组合仍为正态，且方差为
$$
\frac12\left(\left(\sum_{i=1}^d b_i\right)^2+\sum_{i=1}^d b_i^2\right)>0.
$$

记 $\bar Z=d^{-1}\sum_{i=1}^d Z_i$，$\bar Y=d^{-1}\sum_{i=1}^d Y_i=(Z_0+\bar Z)/\sqrt2$。展开 $\sum_i(Y_i-\bar Y)^2\ge0$，得到 $\sum_i Y_i^2\ge d\bar Y^2$。在事件 $\{Z_0\ge2,\ \bar Z\ge0\}$ 上，$\bar Y\ge\sqrt2$，所以 $\sum_i Y_i^2\ge 2d$。又因为 $\bar Z$ 独立于 $Z_0$，并且是方差为 $1/d$ 的中心正态变量，所以 $\Pr(\bar Z\ge0)=1/2$。因此
$$
\Pr\left(\sum_{i=1}^d Y_i^2\ge 2d\right)
\ge\frac12\Pr(Z_0\ge2)
=\frac{1}{2\sqrt{2\pi}}\int_2^\infty e^{-z^2/2}\,dz>0.
$$
这个下界与 $d$ 无关。使上尾一直存在的，是所有坐标中共有的那一项 $Z_0$，而不是例题 1.6 中坐标完全相等的退化情形。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 对 $i\ne j$，翻转第 $i$ 个坐标不改变 $U$ 的分布，却把 $U_iU_j$ 变成 $-U_iU_j$。由 2.1 节的正交不变性，$\mathbb E(U_iU_j)=0$。对角项由命题 2.4 取 $V=e_i$ 得 $\mathbb EU_i^2=1/n$。展开两项内积，便有
$$
\mathbb E[\langle U,x\rangle\langle U,y\rangle]
=\sum_{i,j=1}^n x_i y_j\,\mathbb E(U_iU_j)
=\frac{1}{n}\sum_{i=1}^n x_i y_i
=\frac{\langle x,y\rangle}{n}.
$$

若 $w_1,\ldots,w_k$ 是 $L$ 的一组标准正交基，则
$$
\|P_LU\|^2=\sum_{j=1}^k\langle U,w_j\rangle^2.
$$
用上式取 $x=y=w_j$，每项期望都是 $1/n$，所以 $\mathbb E\|P_LU\|^2=k/n$。对投影长度的平方用马尔可夫不等式，得到
$$
\Pr(\|P_LU\|\ge a)\le\min\!\left\{1,\frac{k}{na^2}\right\}.
$$
$k=0$ 时投影恒为零，所求概率为 $0$；$k=n$ 时投影等于 $U$，长度恒为 $1$，对题设的 $0<a\le1$，所求概率为 $1$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由命题 2.6，$n=5$ 时 $T=\langle U,V\rangle$ 的密度在 $(-1,1)$ 上为 $c_5(1-t^2)$。由于 $\int_{-1}^1(1-t^2)\,dt=4/3$，有 $c_5=3/4$。由 (2.2)，所求事件等价于 $|T|\ge a$，其中 $a=\sin(\pi/4)=1/\sqrt2$。密度对称且没有原子，故概率为
$$
2\cdot\frac34\int_a^1(1-t^2)\,dt
=1-\frac32\left(a-\frac{a^3}{3}\right)
=1-\frac{5\sqrt2}{8}.
$$
命题 2.9 的余弦上界是 $(\cos(\pi/4))^4=1/4$，大于精确值 $1-5\sqrt2/8\approx0.116$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对每个 $1\le i<j\le m$，令
$$
A_{ij}=\{|\theta(U_i,U_j)-\pi/2|\ge\delta\}.
$$
每对向量均匀且独立，满足命题 2.9 的条件。所以 $\Pr(A_{ij})\le(\cos\delta)^{n-1}$。所求事件是所有 $A_{ij}$ 的并集的补集，由并集上界，其概率至少为
$$
1-\binom m2(\cos\delta)^{n-1}.
$$
如果右边为负，可以改用下界 $0$。这里不需要坏事件之间相互独立。

再用命题 2.9 的指数估计，失败概率至多为 $\binom m2 e^{-(n-1)\delta^2/2}$。让这个数不超过 $\eta$ 即可。因此，一个充分条件是
$$
n-1\ge \frac{2}{\delta^2}\log\!\left(\frac{\binom m2}{\eta}\right).
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由命题 2.4，$T$ 与 $U_1$ 同分布。记 $a=\mathbb EU_1^4$、$b=\mathbb E(U_1^2U_2^2)$。由 2.1 节的正交不变性，坐标置换不改变这两类矩，翻转一个坐标则说明含该坐标奇次幂的混合矩为零。用命题 2.4 的固定方向情形，$(U_1+U_2)/\sqrt2$ 与 $U_1$ 同分布。展开其四次方并取期望，得到
$$
a=\frac{2a+6b}{4},
$$
即 $a=3b$。另一方面，将 $\sum_{i=1}^n U_i^2=1$ 两边平方再取期望，得到 $1=na+n(n-1)b$。联立两式便有
$$
\mathbb E T^4=a=\frac{3}{n(n+2)}.
$$

再令 $X=T^2$，$A=\{X\ge1/(2n)\}$。命题 2.4 给出 $\mathbb EX=1/n$，而在 $A$ 的补集上 $X<1/(2n)$，所以 $\mathbb E[X\mathbf 1_A]\ge1/(2n)$。由柯西–施瓦茨不等式，
$$
\frac1{2n}\le\mathbb E[X\mathbf 1_A]
\le\sqrt{\mathbb E[X^2]\Pr(A)}.
$$
代入已算出的 $\mathbb E[X^2]=3/[n(n+2)]$，得到 $\Pr(A)\ge(n+2)/(12n)$。由定义 2.3，
$$
|T|=\sin|\Theta-\pi/2|\le|\Theta-\pi/2|.
$$
故一旦 $A$ 发生，$|\Theta-\pi/2|$ 就至少为 $1/\sqrt{2n}$，从而得到所求概率下界。特别地，若角带半宽比 $1/\sqrt n$ 小一个量级，带外概率不会趋于零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 对一组由 $n$ 个标签标记的向量 $(z_x)$，展开平方距离之和得到
$$
\sum_{\{x,y\}}\|z_x-z_y\|_2^2
=\frac12\sum_{x,y}\|z_x-z_y\|_2^2
=n\sum_x\|z_x\|_2^2-\left\|\sum_x z_x\right\|_2^2,
$$
其中第一项的求和取无序异标签对。原点云和线性映射后的点云都成正负配对，故末项为零。这里 $n=2m$，原平方距离之和为 $4m^2$，投影后的和为 $4m\sum_{i=1}^m\|Ae_i\|_2^2$。因此
$$
R_{\mathrm{tot}}=\frac1m\sum_{i=1}^m\|Ae_i\|_2^2
=\frac{1}{km}\sum_{j=1}^k\sum_{i=1}^m G_{ji}^2
\ \sim\ \frac{\chi^2_{km}}{km}.
$$
这些矩阵元素独立，故第一章练习 1.2 的方差界与引理 3.4 的指数界分别给出
$$
\Pr(|R_{\mathrm{tot}}-1|\ge\varepsilon)\le\frac{2}{km\varepsilon^2},
\qquad
\Pr(|R_{\mathrm{tot}}-1|\ge\varepsilon)\le 2e^{-km\varepsilon^2/8}.
$$

例如，取确定性线性映射 $x\mapsto\sqrt{m}\,x_1$ 到直线。同一个总和公式给出映射后的和仍为 $4m^2$，因为只有 $\pm e_1$ 的像非零，两个平方各为 $m$。但 $e_2$ 和 $-e_2$ 的像都是零，逐对保距已经失败。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 每个指定点对的差向量都固定且非零。由命题 3.3 和引理 3.4，单对失败的概率至多为 $2e^{-k\varepsilon^2/8}$。只对这 $m$ 个失败事件用并集界，得到失败概率至多为 $\min\{1,2m e^{-k\varepsilon^2/8}\}$。因此取
$$
k\ge\left\lceil \frac{8}{\varepsilon^2}\log\frac{2m}{\delta}\right\rceil
$$
就足够。参考点与其余 $100$ 个点组成 $100$ 对，不用数其余点彼此之间的距离。代入 $m=100$、$\varepsilon=1/2$、$\delta=1/20$，取整前的阈值是 $32\log 4000\approx265.41$，所以取 $k=266$ 即可。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对 $s,t\in T$ 且 $s\ne t$，两点的差是 $(t-s)u$，所以
$$
\frac{\|A((t-s)u)\|_2^2}{\|(t-s)u\|_2^2}
=\frac{\|Au\|_2^2}{\|u\|_2^2}.
$$
因而所有异点对都具有同一个平方距离倍率。若这个倍率在指定区间内，则每对都成功；反过来，因为至少有一个异点对，所有点对都成功就要求这个倍率在区间内。

对固定非零的 $u$ 应用命题 3.3 和引理 3.4，整张点云的失败概率至多为 $2e^{-k\varepsilon^2/8}$。所以取
$$
k\ge\left\lceil \frac{8}{\varepsilon^2}\log\frac{2}{\delta}\right\rceil
$$
即可，无须数点对。

任取两个不同的异点对，它们的失败事件其实是同一个事件 $F$。由命题 3.3，公共倍率与 $k^{-1}\sum_{i=1}^k Z_i^2$ 同分布，其中 $Z_i$ 相互独立且服从 $N(0,1)$。这个平均值在 $(0,\ldots,0)$ 的一个邻域内小于 $1-\varepsilon$，在 $(1,\ldots,1)$ 的一个邻域内严格落在成功区间。标准高斯的联合密度处处为正，这两个邻域都有正概率。因此 $0<\Pr(F)<1$，而 $\Pr(F\cap F)=\Pr(F)\ne\Pr(F)^2$，所以这两个失败事件不独立。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 记 $D(z)=\|Az\|_2^2-\|z\|_2^2$。向量 $u+v$ 是 $u+v$ 与 $0$ 的差，$u-v$ 是 $u$ 与 $v$ 的差。由题设的平方距离不等式，
$$
|D(u+v)|\le\varepsilon\|u+v\|_2^2,\qquad
|D(u-v)|\le\varepsilon\|u-v\|_2^2.
$$
差向量若为零，相应不等式两边都是零。

展开平方长度可得 $4\langle u,v\rangle=\|u+v\|_2^2-\|u-v\|_2^2$，对像向量也有同样的恒等式。由 $A$ 的线性性，
$$
\begin{aligned}
|\langle Au,Av\rangle-\langle u,v\rangle|
&=\tfrac14|D(u+v)-D(u-v)|\\
&\le \tfrac{\varepsilon}{4}\bigl(\|u+v\|_2^2+\|u-v\|_2^2\bigr)
=\varepsilon.
\end{aligned}
$$
最后一步是因为两项展开后，交叉项抵消，只剩 $2\|u\|_2^2+2\|v\|_2^2=4$。

再对点对 $\{0,u\}$ 和 $\{0,v\}$ 用平方距离下界，得到 $\|Au\|_2,\|Av\|_2\ge\sqrt{1-\varepsilon}>0$。所以夹角有定义。若 $\langle u,v\rangle=0$，则像向量的内积绝对值至多为 $\varepsilon$，从而
$$
\frac{|\langle Au,Av\rangle|}{\|Au\|_2\|Av\|_2}
\le\frac{\varepsilon}{1-\varepsilon}.
$$
当 $\varepsilon<1/2$ 时，右端小于 $1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 直接计算可知原来的三条边长都是 $1$。由于 $1-\varepsilon>0$，三个像必须不同，按从小到大记为 $a<b<c$。两段相邻距离各不小于 $\sqrt{1-\varepsilon}$，而两端的距离不大于 $\sqrt{1+\varepsilon}$，所以
$$
2\sqrt{1-\varepsilon}\le (b-a)+(c-b)=c-a\le \sqrt{1+\varepsilon}.
$$
两端平方得 $4(1-\varepsilon)\le1+\varepsilon$，即 $\varepsilon\ge 3/5$。

令 $h=\sqrt{2/5}$，取线性映射 $L(x_1,x_2)=2h x_1$。三个顶点的像从小到大是 $0,h,2h$，三对平方距离分别为 $h^2,h^2,4h^2$，即 $2/5,2/5,8/5$，恰好都落在 $[1-3/5,1+3/5]$ 内。因此最小误差是 $3/5$，而且可以由线性映射达到。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 在标准正态的密度积分中配方：
$$
\mathbb E e^{tG}=\frac1{\sqrt{2\pi}}\int_{\mathbb R} e^{tx-x^2/2}\,dx
=e^{t^2/2}\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-(x-t)^2/2}\,dx=e^{t^2/2}.
$$
所以 $G$ 有尺度 $1$。$\varepsilon$ 中心化且取值于 $[-1,1]$，由引理 4.3 也有尺度 $1$。二者方差均为 $1$，由命题 4.2，尺度不能小于标准差，所以任何尺度都至少为 $1$。独立性给出 $2G-\varepsilon$ 的尺度 $\sqrt{2^2+(-1)^2}=\sqrt5$，而其方差也为 $4+1=5$，所以这个尺度不能再减小。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** $\sum_i w_i=1$ 确保估计量期望为 $m$。由 Cauchy–Schwarz，
$$
1=\left(\sum_i (w_iL_i)L_i^{-1}\right)^2
\le \left(\sum_i w_i^2L_i^2\right)\left(\sum_i L_i^{-2}\right).
$$
最小分母因而至少为 $(\sum_i L_i^{-2})^{-1}$。等号恰当且仅当 $(w_iL_i)_i$ 与 $(L_i^{-1})_i$ 成比例，利用权重和为一可得唯一的最优权重 $w_i=L_i^{-2}/\sum_jL_j^{-2}$。这些权重确实令两向量成比例，故下界取到。对 $L_1=1,L_2=2$，权重为 $4/5,1/5$，最小分母为 $4/5$。这个选择是最小化 Hoeffding 界中只用区间长度的分母，不一定等同于按实际方差选权重。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 若 $a=0$ 或 $b=0$，由命题 4.2 相应变量为零，结论立即成立。以下设两者正。命题 4.2 给它们有限二阶矩，因此 $\mathbb E|XY|\le(\mathbb EX^2\,\mathbb EY^2)^{1/2}<\infty$。对整数 $p\ge2$，Cauchy–Schwarz 和式（4.4）给出
$$
\mathbb E|XY|^p
\le(\mathbb E|X|^{2p}\,\mathbb E|Y|^{2p})^{1/2}
\le 2(2ab)^p p!.
$$
用 $|x-y|^p\le 2^{p-1}(|x|^p+|y|^p)$ 及 $|\mathbb E XY|^p\le\mathbb E|XY|^p$，得到 $\mathbb E|W|^p\le 2^p\mathbb E|XY|^p\le 2(4ab)^p p!\le (8ab)^p p!$。计算中没有把 $\mathbb E|XY|^p$ 分成两个期望，只用 Cauchy–Schwarz 给乘积上界，故不要求独立。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** $\sigma=0$ 时每项几乎必然为零。对 $\sigma>0$，令 $U=\max_j|Z_j|$，由各项的尾界取并集，
$$
\Pr(U\ge u)\le\min(1,2m e^{-u^2/(2\sigma^2)})\qquad(u>0).
$$
又有 $\mathbb EU<\infty$，因为 $U\le\sum_j|Z_j|$。对每个 $t>0$，$e^{tU}$ 是各 $e^{tZ_j},e^{-tZ_j}$ 中最大的一个，故不超过这些指数的和。Jensen 不等式与式（4.1）给出
$$
e^{t\mathbb E U}\le\mathbb E e^{tU}\le 2m e^{\sigma^2 t^2/2},
\qquad
\mathbb EU\le\frac{\log(2m)}{t}+\frac{\sigma^2t}{2}.
$$
取 $t=\sqrt{2\log(2m)}/\sigma$，得到 $\sigma\sqrt{2\log(2m)}$。并集界和指数和的估计均未使用独立性。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由命题 1.3 的一维情形，$\mathbb E e^{tW_i}=e^{-t}/\sqrt{1-2t}$ 在 $t<1/2$ 时有限，在 $t\ge1/2$ 时发散，故不满足定义 4.1 的全实轴条件。对 $|t|\le1/4$，用对数的收敛幂级数，
$$
\log\mathbb E e^{tW_i}=-t-\tfrac12\log(1-2t)
=\tfrac12\sum_{k\ge2}\frac{(2t)^k}{k}
\le \tfrac14\sum_{k\ge2}(2|t|)^k
=\frac{t^2}{1-2|t|}\le2t^2 .
$$
由独立性，在 $0<t\le1/4$ 时，上尾 $\Pr(\sum_iW_i\ge nu)$ 不超过 $\exp(-ntu+2nt^2)$。$0<u\le1$ 时取 $t=u/4$ 让指数等于 $-nu^2/8$；$u\ge1$ 时取 $t=1/4$，指数为 $-nu/4+n/8\le-nu/8$。下尾用 $-W_i$，对数矩母函数的界仍为 $2t^2$，所以上下相加分别得到 $2e^{-nu^2/8}$、$2e^{-nu/8}$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 对矩阵 $A:\mathbb R^{d_2}\to\mathbb R^{d_1}$，有
$$
\|A\|_{\mathrm{op}}=\max_{\|x\|_2=\|y\|_2=1}|x^{\mathsf T}Ay| .
$$
一向是 Cauchy–Schwarz；反向对给定 $y$ 且 $Ay\ne0$ 取 $x=Ay/\|Ay\|_2$，再对 $y$ 取最大，零矩阵则直接成立。选达到最大的一对 $(x,y)$，再取网点 $u,v$ 使 $\|x-u\|_2\le\varepsilon_1$、$\|y-v\|_2\le\varepsilon_2$。由
$$
x^{\mathsf T}Ay-u^{\mathsf T}Av=(x-u)^{\mathsf T}Ay+u^{\mathsf T}A(y-v),
$$
右侧两项的绝对值和不超过 $(\varepsilon_1+\varepsilon_2)\|A\|_{\mathrm{op}}$。移项即得所求。一般矩形矩阵的输入和输出空间本来就不同；即使是方阵，斜对称非零矩阵的 $x^{\mathsf T}Ax$ 也可以对所有 $x$ 恒为零，故不能只检查这种二次型。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 对任何固定向量 $y\ne0$，让网中的 $v$ 距 $y/\|y\|_2$ 不超过 $1/2$。则 $|\langle v,y\rangle|\ge\|y\|_2-|\langle v-y/\|y\|_2,y\rangle|\ge\|y\|_2/2$，对 $y=0$ 也成立。由引理 5.2 可以固定大小不超过 $5^d$ 的这张网。每个固定 $v$ 下，$\langle v,\bar X\rangle$ 是 $n$ 个独立尺度不超过 $K$ 的投影的平均，次高斯尺度不超过 $K/\sqrt n$。用命题 4.2 在阈值 $r/2$ 处控制各网点，再取并集，即得 $2\cdot5^d e^{-n r^2/(8K^2)}$ 的界。

直接展开中心化样本矩阵得 $\widetilde\Sigma=\widehat\Sigma-\bar X\bar X^{\mathsf T}$。秩一矩阵 $\bar X\bar X^{\mathsf T}$ 的算子范数等于 $\|\bar X\|_2^2$，因为对任意单位 $v$ 有 $\|\bar X\bar X^{\mathsf T}v\|_2\le\|\bar X\|_2^2$，在 $\bar X\ne0$ 时对 $v=\bar X/\|\bar X\|_2$ 取等。令
$$
z_1=d\log9+\log(4/\delta),\qquad z_2=d\log5+\log(4/\delta).
$$
分别以失败概率 $\delta/2$ 用式（5.3）和上面的均值尾界，后一式取 $r^2=8K^2z_2/n$。由三角不等式，以至少 $1-\delta$ 的概率，
$$
\|\widetilde\Sigma-\Sigma\|_{\mathrm{op}}
\le32K^2\!\left(\sqrt{z_1/n}+z_1/n\right)+8K^2z_2/n .
$$
两个控制事件可以依赖，因为这里只使用了并集界。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** $n<d$ 时，至多 $n$ 个样本的张成空间有非零正交补。取补中的单位向量 $v$，则 $\widehat\Sigma v=0$。于是
$$
|v^{\mathsf T}(\widehat\Sigma-\Sigma)v|=v^{\mathsf T}\Sigma v\ge\lambda_{\min}(\Sigma)>0.
$$
对称矩阵的算子范数不小于这一个方向的绝对值，得所求界。对 $\widetilde\Sigma$，中心化样本满足 $\sum_i(X_i-\bar X)=0$，它们的张成空间维数至多 $n-1$，只要 $n\le d$，同样的正交补论证仍成立。

当 $n\ge d+1$，这个结论不再对所有样本排列成立。事实上，在 $\mathbb R^n$ 取 $d$ 个相互正交的单位列向量，都与全一向量正交，把它们排成矩阵 $U$。令 $r_i\in\mathbb R^d$ 为第 $i$ 行的转置，则 $\sum_i r_i=0$、$\sum_i r_i r_i^{\mathsf T}=I_d$。取 $X_i=\sqrt n\,\Sigma^{1/2}r_i$，其中 $\Sigma^{1/2}$ 是由正特征值开平方得到的对称平方根。此时 $\bar X=0$ 且 $\widetilde\Sigma=\Sigma$，所以不可能再有严格正的统一下界。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 由独立等概率符号，$\mathbb E X=0$。单个样本外积是 $d e_J e_J^{\mathsf T}$，对 $J$ 取期望得到 $\Sigma=I_d$。固定任意坐标 $j$，$|\langle X,e_j\rangle|=\sqrt d$ 的概率为 $1/d$，其余时候为零。若单位方向共同尺度为 $K$，对该方向在阈值 $\sqrt d$ 使用式（4.2），得到
$$
\frac1d\le2e^{-d/(2K^2)},\qquad
K\ge\sqrt{\frac{d}{2\log(2d)}} .
$$
这里 $K>0$ 是必要的，因为每个坐标方差为 $1$。虽然 $\Sigma$ 恰是单位矩阵，共同次高斯尺度却不能在 $d$ 增大时保持不变。

对 $n=d$ 个样本，记 $C_j$ 为第 $j$ 个轴被抽到的次数，则 $\widehat\Sigma=\operatorname{diag}(C_1,\ldots,C_d)$。若每个轴都被抽到一次，矩阵就是 $I_d$；否则由于 $\sum_j C_j=d$，至少一个轴未被抽到，相应方向误差为 $1$。所有轴各抽到一次的概率为 $d!/d^d$，因为独立抽出 $d$ 个轴标签共有 $d^d$ 个等可能序列，其中 $d!$ 个是排列。故 $\Pr(\|\widehat\Sigma-I_d\|_{\mathrm{op}}\ge1)=1-d!/d^d$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 对任意样本，$\widehat\Sigma_X=B\widehat\Sigma_Z B^{\mathsf T}$；由总体矩 $\Sigma_X=BB^{\mathsf T}$。故
$$
\|\widehat\Sigma_X-\Sigma_X\|_{\mathrm{op}}
\le\|B\|_{\mathrm{op}}^2\|\widehat\Sigma_Z-I_r\|_{\mathrm{op}},
$$
这里使用了算子范数的乘法上界和 $\|B^{\mathsf T}\|_{\mathrm{op}}=\|B\|_{\mathrm{op}}$；后一个等式也可由练习 5.1 中的双向量最大值公式看出。又由
$$
\|BB^{\mathsf T}\|_{\mathrm{op}}=\sup_{\|u\|_2=1}u^{\mathsf T}BB^{\mathsf T}u
=\sup_{\|u\|_2=1}\|B^{\mathsf T}u\|_2^2=\|B\|_{\mathrm{op}}^2,
$$
对 $r$ 维向量 $Z$ 使用式（5.3），便得到题给上界。球面网用于估计 $Z$ 的协方差误差，所以计入的是 $r$ 维球面的大小，随后乘上 $B$ 只是确定性的范数估计。没有逆矩阵参与；$B$ 即使不满秩或为零，结论仍成立。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 替换 $X_i$ 对 $F$ 的影响绝对值至多 $|a_i|$，所以若 $C=\sum_i a_i^2>0$，式（6.2）给
$\mathbb P(|F-\mathbb EF|\ge u)\le 2\exp(-2u^2/C)$；若 $C=0$，则 $F$ 恒为零。复制输入改变值的概率是 $p_i(1-p_i)+(1-p_i)p_i$。一旦改值，$F$ 的变化平方为 $a_i^2$。所以式（6.4）右边是 $\sum_i a_i^2p_i(1-p_i)$，恰等于由输入独立、协方差为零算出的和的真实方差。负权重与零权重都已经包含在这些平方里；当某个 $p_i=0$ 或 $1$ 时，相应替换根本不改值。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 记 $D_j=n^{-1}\sum_i f_j(X_i)-\mathbb Ef_j(X_1)$。更换一条记录使每个 $D_j$ 的变化绝对值都不超过 $1/n$；取绝对值与最大值也不放大这个统一差界，所以 $C=1/n$，得到所需上尾。分别对每个 $j$，由第四章的独立和指数矩界，
$\mathbb E e^{\pm\lambda D_j}\le e^{\lambda^2/(8n)}$。对 $\lambda>0$，$e^{\lambda T}\le \sum_j(e^{\lambda D_j}+e^{-\lambda D_j})$，无需各 $j$ 独立。因此
$$
\mathbb ET\le\lambda^{-1}\log \mathbb Ee^{\lambda T}
\le\frac{\log(2m)}{\lambda}+\frac{\lambda}{8n}.
$$
取 $\lambda=\sqrt{8n\log(2m)}$，得到 $\sqrt{\log(2m)/(2n)}$。它是对中心 $\mathbb ET$ 的额外控制，并没有把 $\mathbb ET$ 当成零。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 用 $h(X_i,X_j)=(1+X_iX_j)/2$ 得 $\mathbb ET=1/2$。每个 $X_iX_j$ 均值零、方差一。不同配对若没有共同下标，乘积期望为零；若共用一个下标，例如 $i$，则 $(X_iX_j)(X_iX_k)=X_jX_k$，两者独立且均值零，期望仍为零。故不同中心化配对项协方差为零，尽管不需要对它们作联合独立的假设。算得
$$
\operatorname{Var}T=\frac1{4\binom n2}.
$$
例 6.2 用的 $c_i=2/n$ 仍然有效，由范围给的方差界 $C/4$ 是 $1/n$。在这个例子中真实方差的阶为 $n^{-2}$，比仅用最坏替换幅度所得的 $n^{-1}$ 更好。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 写 $q=1-p$，则 $F=0$ 当且仅当全为零，故真实方差为 $q^n(1-q^n)$。比较 $F(X)$ 与 $F(X^{(i)})$，只有在其他 $n-1$ 个标记全为零、且 $X_i\ne X_i'$ 时才改值，变化平方等于 $1$，其期望为 $q^{n-1}\cdot 2pq=2pq^n$。式（6.4）给 $npq^n$。另一方面 $1-q^n$ 是至少一个标记成功的概率，按并集界至多 $np$，乘 $q^n$ 后便直接得到同一个方差上界。若大多数样本中已有一个成功，改动一个普通位置几乎总不影响最大值。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 实际 $F=Y$，均值 $1/2$，两种取值都恰好偏离均值 $1/2$，所以给定事件的概率为 $1$。错误套式（6.2）则会得到 $2e^{-n/2}$（$n\ge2$ 时严格小于 $1$）。在揭示 $X_1$ 时，原本尚未揭示的所有坐标现在已经都等于 $X_1$，其条件律显然依赖刚揭示的值。因此平均“同一批未来坐标”来比较两个条件均值这一步不成立；$M_1-M_0=Y-1/2$ 的区间长度是 $1$，不是 $1/n$。逐坐标人工替换的稳定性并没有补回被依赖破坏的抽样信息。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 记 $B=\|a\|$。线性组合 $a^\top G$ 为均值零、方差 $B^2$ 的高斯，指数矩恰为 $Z=e^{\lambda^2B^2/2}$，所以式（7.5）取等号。对 $\lambda$ 微分（线性高斯的所有指数矩均有限，局部可支配）得 $\mathbb E[h\log h]=\lambda Z'=\lambda^2 B^2Z$。减去 $Z\log Z$ 后，熵成为 $\lambda^2 B^2Z/2$。另一方面 $\nabla h=\lambda a h$，所以式（7.4）右边直接算出来也是 $\lambda^2 B^2Z/2$。这里计算的是两端的实际值，没有未经延拓就用有界函数版不等式涵盖这个 $h$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 反三角不等式表明 $R$ 对向量输入的 Lipschitz 常数为 $1$。由式（7.5）取对数，因所有指数矩在零附近有限，可将中心化后的对数指数矩在 $\lambda=0$ 展开为 $\lambda^2\operatorname{Var}R/2+o(\lambda^2)$，故 $\operatorname{Var}R\le1$。又 $\mathbb E R^2=\sum_i\mathbb E G_i^2=d$，所以 $d-1\le(\mathbb ER)^2\le d$，取非负平方根。式（7.5）给 $\mathbb P(|R-\mathbb ER|\ge u)\le 2e^{-u^2/2}$；因为 $\mathbb ER\le\sqrt d$，事件 $R\ge\sqrt d+u$ 蕴含 $R-\mathbb ER\ge u$，上尾不超过 $e^{-u^2/2}$。这并没有声称 $R$ 的均值正好是 $\sqrt d$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 两组数的最大值之差的绝对值至多是各分量差绝对值的最大值，故 $|f(x)-f(y)|\le\max_j|a_j^\top(x-y)|\le B\|x-y\|$。对 $\lambda>0$，
$$
e^{\lambda\mathbb E f(G)}\le\mathbb E e^{\lambda f(G)}
\le\sum_{j=1}^m \mathbb E e^{\lambda a_j^\top G}
\le m e^{\lambda^2B^2/2}.
$$
第一步用 Jensen，随后只加总各指数矩，无需独立。取 $\lambda=\sqrt{2\log m}/B$，便得 $\mathbb E f(G)\le B\sqrt{2\log m}$。以这个上界加 $u$ 作门槛，事件包含于 $f(G)-\mathbb E f(G)\ge u$，由定理 7.3 得所述概率界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $\mathbb EG_i^2=1$ 且 $\mathbb EG_i^4=3$，所以每个平方减一的方差是 $2$，各项独立而给出 $\operatorname{Var} f(G)=2\sum_i c_i^2$。梯度分量为 $2c_i x_i$，式（7.6）右边等于 $4\sum_i c_i^2$。若 $c_j\ne0$，取 $\lambda$ 与 $c_j$ 同号且满足 $\lambda c_j\ge1/2$，则 $\mathbb E e^{\lambda c_j(G_j^2-1)}=\infty$，因为高斯积分中的二次项不再压低远处尾部。独立性及正的被积函数使整个指数矩也无穷，不能由任何有限的全参数次高斯尺度控制。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 样本均值为 $\overline Y=\sqrt\rho\,V+(\sqrt{1-\rho}/n)\sum_{i=1}^n\varepsilon_i$，作为独立输入坐标的线性函数，其精确 Lipschitz 常数是系数向量的长度 $\sqrt{\rho+(1-\rho)/n}$。由输入独立，真实方差等于同一长度的平方 $\rho+(1-\rho)/n$。当 $n>1$ 且 $\rho>0$，该方差严格大于 $1/n$；按式（7.5）在零附近所隐含的方差界，$1/\sqrt n$ 无法覆盖真实波动。共同的 $V$ 被重复加到每个 $Y_i$，取均值不会把它除小到独立噪声的量级；$\rho$ 固定时方差趋于 $\rho$。

</div>



## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 恒等式 $\max(U,V)=(U+V+|U-V|)/2$ 使两个中心化项的期望消失。$U-V$ 服从 $N(0,d^2)$，故 $\mathbb E|U-V|=d\sqrt{2/\pi}$，其中 $d=0$ 也成立。于是 $\mathbb E\max(U,V)=d/\sqrt{2\pi}$。单位方差下 $d^2=2-2\rho$，两组期望分别是 $1/\sqrt\pi$ 与 $\sqrt{3/(2\pi)}$。负相关的那一组更大，不是因为单个变量的方差变大。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 二者的唯一非平凡差都是 $2G$，方差为 $4$。最大值分别为 $|G|$ 和 $|G|+H$，期望同为 $\sqrt{2/\pi}$。第一组的最大值不超过 $0$ 只发生在零概率的 $G=0$。第二组 $G+H,-G+H$ 的协方差为 $-1+1=0$，方差都是 $2$，故由联合高斯性知它们独立，最大值不超过 $0$ 的概率是 $1/4$。这里增量相同，但两组的边际方差分别是 $1$ 与 $2$，不满足定理 8.3 的方差假设。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 记标准高斯分布函数为 $\Phi$。$X$ 的最大值只看两个独立变量，故其分布函数为 $\Phi(u)^2$；$Y$ 的是 $\Phi(u)^4$。两组各坐标方差同为 $1$，而 $X$ 的非对角协方差在重合的两对坐标处为 $1$，在其他处为 $0$；$Y$ 的非对角协方差全为 $0$。所以定理 8.3 给出的方向是 $\Phi(u)^2\ge\Phi(u)^4$，直接公式也验证了这一点。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 两组各自的坐标差恒为零，而最大值分别为 $2G,H$。阈值 $u$ 处的分布函数分别为 $\Phi(u/2)$、$\Phi(u)$。对 $u>0$，前者小于后者；对 $u<0$，不等式反向。因此分布比较没有一个统一方向。两者期望均为零，仍符合用相同增量方差双向套用定理 8.2 得到的等号。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 在指标点 $s,t$ 处，左侧过程的增量方差为 $\|A(s-t)\|^2$，至多 $\|A\|^2\|s-t\|^2$，而这个上界正是过程 $t\mapsto\|A\|\langle G,t\rangle$ 的增量方差。两个过程均中心化，故定理 8.2 给出结论，也包含零算子。把 $T$ 平移 $v$，两边随机最大值分别加 $\langle H,Av\rangle$ 和 $\langle G,v\rangle$，它们均值为零。对题给正方形，$\|A\|=1$，投影一边的最大值是 $|H|$，而原图形一边的是 $|G_1|+|G_2|$。两者期望分别为 $\sqrt{2/\pi},2\sqrt{2/\pi}$，上界这里并不取等。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 任意两不同的标准基向量相距 $\sqrt2$。因为中心须在 $T$ 内，半径 $u<\sqrt2$ 的球只能盖住自己的中心，故 $N(u)=n$；若 $u\ge\sqrt2$，闭球允许包含边缘，一个中心即可。式（9.2）以 $D=\sqrt2$ 给 $w(T)\le12\sqrt{2\log n}$。下界取 $m=n,r=\sqrt2$，得 $w(T)\ge c_*\sqrt{2\log n}$。直接用引理 9.1 于这组单位方差读数，常数可改进至 $w(T)\le\sqrt{2\log n}$。三种估计都指向 $\sqrt{\log n}$ 量级。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 对任一样本 $G=(G_1,G_2)$，在四个顶点中可分别挑两个坐标的符号，故最大值为 $a|G_1|+b|G_2|$。于是 $w(T)=(a+b)\sqrt{2/\pi}$。全体四点的最小距离是 $2a$，对应量为 $2a\sqrt{\log4}$；最长对角的两点距离是 $2\sqrt{a^2+b^2}$，对应量为 $2\sqrt{a^2+b^2}\sqrt{\log2}$。后者不小于前者，因为 $a^2+b^2\ge2a^2$，且仅在 $a=b$ 时二者相等。点数翻倍没有补偿被迫把分离半径缩短的损失。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 有 $D\le L$。若 $D=0$，宽度为零。否则对 $0<u\le D$，把参数区间等分成 $\lceil L/u\rceil$ 段，取所有端点的像作中心，段内到某个端点的参数距离不超过 $u/L$。所以
$$
N(u)\le \lceil L/u\rceil+1\le L/u+2\le3L/u.
$$
由式（9.2）扩充积分到上端 $L$，再令 $u=Le^{-s}$，得到
$$
w(T)\le12L\int_0^\infty \sqrt{\log 3+s}\,e^{-s}ds
\le12L\big(\sqrt{\log3}+2\big),
$$
最后用 $\sqrt{\log3+s}\le\sqrt{\log3}+\sqrt s\le\sqrt{\log3}+1+s$。中心数控制的是沿一条参数区间的移动，不是把环境的所有方向都填满，因此没有出现 $n$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 平移后的最大值是 $\sup_{t\in T}\langle G,t\rangle+\langle G,a\rangle$，取期望便给宽度不变。若 $T=\{0\}$，原最大值是常数零；平移为 $\{a\}$ 后最大值服从均值零、方差 $\|a\|^2$ 的高斯律，方差可以任意大。两个指标集都是单点，故直径和覆盖积分都是零。这恰说明增量几何并不记录所有坐标共有的波动。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 一个半径 $r$ 的闭球内任意两点距离至多 $2r$，所以任意 $r$-覆盖的每个球至多含一个严格 $2r$-分离点，得 $M(2r)\le N(r)$。再取一个最大 $r$-分离点集，若有点没被其闭半径 $r$ 球盖住，该点离所有中心都严格大于 $r$，可以添进去，矛盾。因此 $N(r)\le M(r)$。若 $N(r)\ge2$，对这个点集用（9.3）即给
$$
\mathbb E\max_{t\in T}X_t\ge c_*r\sqrt{\log M(r)}
\ge c_*r\sqrt{\log N(r)}.
$$
两个点距离恰好为 $r$ 时，闭 $r$-球从一个点便盖住两个点，严格 $r$-分离也只能选一个点。如果改用开球，覆盖要两个中心却仍只能严格分离出一个点；若把分离改成“大于等于”，则对任意两点距离恰好为 $2r$、且 $T$ 中还有它们的中点的情形，中心的闭 $r$-球可盖住三点，两个端点却能组成非严格 $2r$-分离集。因此前一条不等式确实要用严格分离。

</div>

## 第十章　高斯读数平方后，哪几个方向控制尾部

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** $Q=2(Z_1^2-1)-(Z_2^2-1)$。由独立性，方差为 $2(2^2+(-1)^2)=10$，指数矩为
$$
\mathbb E e^{\theta Q}=\frac{e^{-\theta}}{\sqrt{(1-4\theta)(1+2\theta)}}
\quad\text{当且仅当 }-1/2<\theta<1/4.
$$
在该区间外至少一个正态积分发散。因 $F=\sqrt5,M=2$，双尾界为 $\Pr(|Q|>2\sqrt{5x}+4x)\le2e^{-x}$。$A$ 有负特征值，不能直接套半正定情形的加强下尾。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 正交变化后前 $r$ 个权重为 $1$，其余为零，所以为 $\chi_r^2$，均值为 $r$。上偏的相对阈值是 $2\sqrt{x/r}+2x/r$，下偏的相对阈值是 $2\sqrt{x/r}$；各自超过阈值的概率不超过 $e^{-x}$。对所述坐标投影，符号输入的平方全部为 $1$，二次型恒为 $r$，不是 $\chi_r^2$。因此高斯等价变换和独立高斯平方不能照搬到任意各向同性输入。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 合并向量 $(G,H)$ 的对称矩阵为
$$
A=\begin{pmatrix}0&C/2\\ C^{\mathsf T}/2&0\end{pmatrix}.
$$
展开二次型时两块各贡献 $G^{\mathsf T}CH/2$。$\operatorname{tr} A=0$，$\|A\|_{\mathrm F}=\|C\|_{\mathrm F}/\sqrt2$；由 $A^2$ 的两对角块为 $CC^{\mathsf T}/4$ 与 $C^{\mathsf T}C/4$，可得 $\|A\|_{\mathrm{op}}=\|C\|_{\mathrm{op}}/2$。所以方差为 $\|C\|_{\mathrm F}^2$，绝对值超过 $\sqrt{2x}\|C\|_{\mathrm F}+x\|C\|_{\mathrm{op}}$ 的概率不超过 $2e^{-x}$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 两矩阵的 Frobenius 范数都为 $1$，所以居中后的方差都是 $2$。但两者的算子范数分别为 $1$ 和 $1/\sqrt r$。取同一个 $x>0$，阈值分别为 $2\sqrt x+2x$ 与 $2\sqrt x+2x/\sqrt r$，对应双尾概率都不超 $2e^{-x}$。对 $A_2$，方程 $\sqrt x=x/\sqrt r$ 的正解是 $x=r$；低于此置信指数时平方根项更大，高于它时线性项更大。相同的方差并未规定线性尾尺度。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** $Y^{\mathsf T}AY=Y_1Y_2$，两个坐标独立、零均值，中心为零，方差为 $\mathbb E Y_1^2\mathbb E Y_2^2=4$。白化后，$B=\operatorname{diag}(2,1)A\operatorname{diag}(2,1)$ 的两个非对角项均为 $1$，特征值为 $\pm1$，故 $F=\sqrt2,M=1$，尾界阈值为 $2\sqrt{2x}+2x$，方差公式给出同样的 $4$。

</div>

## 第十一章　一张高斯矩阵把所有方向拉长或缩短多少

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 在两个双线性和相乘后，只有同一个条目的积有非零协方差，所以
$$
\operatorname{Cov}(u^{\mathsf T}Gv,u'^{\mathsf T}Gv')=\sum_{i,j} u_i u'_i v_j v'_j=ab.
$$
共用 $\gamma$ 再加上 $1$。而 $Y$ 的两个独立向量贡献 $b$ 和 $a$。两组阵列方差均为 $2$，故 $Y$ 的增量方差减去 $X$ 的增量方差等于 $2(K_X-K_Y)=2(1-a)(1-b)\ge0$。若是同一行，则同一个输入 $v$ 给 $a=1$，差为零；异行也保持非负，正是引理 11.1 的比较前提。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 一行向量总有与其正交的单位输入，所以 $s_-=0$。$s_+=\sqrt{G_{11}^2+G_{12}^2}$，求二维标准高斯的极坐标得其密度为 $r e^{-r^2/2}$（$r>0$），平均为 $\sqrt{\pi/2}$。期望上界为 $\sqrt{2/\pi}+\sqrt{\pi/2}$，略大于真实值；下界为 $\sqrt{2/\pi}-\sqrt{\pi/2}<0$，比定义上已有的非负性更弱。此处的下端必须计入输入的零空间。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 取 $t=\sqrt{2\log(2/\alpha)}$，失败界恰为 $\alpha$。令 $\delta=(\sqrt d+1+t)/\sqrt m\ge0$，$2\delta+\delta^2\le\varepsilon$ 等价于 $\delta\le\sqrt{1+\varepsilon}-1$。因而任取整数
$$
m\ge
\left\lceil
\frac{\big(\sqrt d+1+\sqrt{2\log(2/\alpha)}\big)^2}{(\sqrt{1+\varepsilon}-1)^2}
\right\rceil
$$
就足够。这里是保证，不是对达到该误差的最小样本量的主张。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 逐列暴露 $G$：前 $k<d$ 列生成的子空间维数至多 $k$，是 Lebesgue 零测集；给定前列后，第 $k+1$ 列仍有标准高斯密度，落在该空间里的条件概率为零。有限次归纳得几乎必然满秩。可是当 $m=d$ 时，$\sqrt{m-1}-\sqrt d-t<0$，式（11.3）只给 $s_-\ge0$。满秩陈述只排除精确等于零，不给出固定数值的高概率下界。对任意指定的 $r>0$，所有条目落在足够小的零邻域都有正概率，并使 $\|G\|_{\mathrm F}<r$、从而 $s_-<r$，所以也没有对几乎所有矩阵统一适用的正下界。若允许下界依赖失败概率，对固定维数可从无零点原子的概率连续性得到某个分位数，却没有从式（11.3）得到它的量级。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 令 $w=Av,w'=Av'$、$a=u^{\mathsf T}u'$。第一族的增量方差为 $\|w\|^2+\|w'\|^2-2a\,w^{\mathsf T}w'$，第二族的对应量为 $2M^2(1-a)+\|w-w'\|^2$。相减得到 $2(1-a)(M^2-w^{\mathsf T}w')\ge0$，因 $\|w\|,\|w'\|\le M$。用 Sudakov–Fernique 从有限网过渡到球面，得到第一族最大值的期望不超过 $M\mathbb E\|g_m\|+\mathbb E\|Ag_d\|$。由 Cauchy–Schwarz，第二项不超 $\sqrt{\mathbb E\|Ag_d\|^2}=\sqrt{\operatorname{tr}\Sigma}$，第一项不超 $M\sqrt m$。函数 $G\mapsto\|GA\|_{\mathrm{op}}$ 关于条目是 $M$-Lipschitz，故
$$
\Pr(\|GA\|_{\mathrm{op}}>M\sqrt m+\sqrt{\operatorname{tr}\Sigma}+Mt)\le e^{-t^2/2}\quad(t>0).
$$
若 $M=0$，事件为空。仅此上尾不能保证最短伸缩为正；例如 $\Sigma$ 奇异就直接留下零方向。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 绝对投影分别落在 $[0,1]$、$(1,2)$、$[2,\infty)$，所以 $\psi_1$ 的值为 $0,1/2,1$，平均为 $1/2$。平方平均是 $(1/4+9/4+25/4)/3=35/12$，确实不小于 $t^2/2=1/2$。这个计算只约束这一个方向的 Rayleigh 商；另一个方向可能与所有样本正交。要控制最小特征值，需要先给一样的下界，再对所有单位方向取下确界。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 变换后的三个向量是 $(0,0),(1,1),(0,0)$。按 $(+,+),(+,-),(-,+),(-,-)$ 枚举，变换后的绝对上确界是 $2,0,0,2$，平均为 $1$。直接用原向量时，同一顺序的绝对上确界为 $2,4,4,2$，平均为 $3$：同号由 $(1,1)$ 达到，异号由 $(2,-2)$ 达到。由于 $L=1$，引理右侧等于 $2\cdot3=6$，大于 $1$；收缩界并未说在这个例子中常数二是最优的。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 符号平方为一，故 $\mathbb E[XX^\top]=d\sum_{j=1}^d(1/d)e_je_j^\top=I_d$。对方向 $e_j$，绝对投影在 $J=j$ 时等于 $\sqrt d$，其它时候为零；所以门槛 $0<2t\le\sqrt d$ 的达标概率是 $1/d$。样本数 $n<d$ 时最多访问 $n$ 个坐标，必有一个未访问方向，其经验平方平均就是零。等价地，$n$ 个秩一矩阵的和的秩至多为 $n$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 记 $\pi=1/(2M^2)$，有 $\pi M^2=1/2$ 且 $(1-\pi)b^2=1/2$，所以总体二阶矩恰为一。由 $1/\sqrt2\le b<M$，取 $t=1/4$ 时每次绝对投影都至少为 $2t=1/2$，可取 $q=1$，并且每份样本的平方平均至少为 $b^2$。相反，$M$ 次中至少有一次尖峰的概率是
$$
1-(1-\pi)^M\sim\frac1{2M}.
$$
例如用并集上界 $M\pi$ 和下界 $M\pi-\binom M2\pi^2$ 即可验证这个等价式。在这个事件上平方平均至少为 $M^2/M=M$。因此在总体矩和小球常数相同的一族分布中，经验上端仍可能以约 $1/(2M)$ 的机会达到 $M$；小球条件不能提供统一的指数级上尾控制。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 给定样本 $x_i$，独立公平符号满足 $\mathbb E_\epsilon[\epsilon_i\epsilon_j]=0$（$i\ne j$）及 $\mathbb E_\epsilon[\epsilon_i^2]=1$，于是
$$
\mathbb E_\epsilon\left\|\frac1n\sum_i\epsilon_ix_i\right\|^2
 =\frac1{n^2}\sum_i\|x_i\|^2.
$$
内层 Cauchy–Schwarz 将范数的期望控制在上式平方根以内。再对原样本用 Jensen 不等式把平方根移到期望外，并用线性期望 $\sum_i\mathbb E\|X_i\|^2=n\mathbb E\|X\|^2$，得到 $\sqrt{\mathbb E\|X\|^2/n}$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 四次展开中，每种符号出现偶数次的项才不消失。四次都取同一个坐标，贡献 $\sum_i u_i^4$；两对不同坐标，每对有六种排列，贡献 $6\sum_{i<j}u_i^2u_j^2$。故对单位方向
$$
\mathbb E(u^\top Z)^4=3\left(\sum_i u_i^2\right)^2-2\sum_i u_i^4\le3 .
$$
独立公平符号还给 $\mathbb E ZZ^\top=I$，所以满足定理假设，取 $B=3,\ p=2$ 即得 $q=1/12$（投影门槛 $1/\sqrt2$）与 $c_*=1/192$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 三阶投影矩对应 $2p=3$，所以 $p=3/2$；给定的矩上界是 $B=2$。于是 $p/(p-1)=3$、$1/(p-1)=2$，故
$$
\Pr(|u^\top Z|\ge1/\sqrt2)\ge 2^{-3}\cdot 2^{-2}=\frac1{32}.
$$
按定理的样本量要求取足样本，就有原坐标的相对下界 $\widehat\Sigma\succeq(1/512)\Sigma$，因为 $c_*=q/16$。这里没有额外假设四阶矩有限。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 练习 12.3 已算得 $\Sigma=I$，无需改变坐标。给定 $J=j$，四次投影是 $d^2u_j^4$，因而总体均值为 $d\sum_j u_j^4\le d(\sum_j u_j^2)^2=d$。坐标向量取得等号，所以最佳统一四阶矩上界为 $B=d$。引理得到 $q=1/(4d)$；在坐标方向，达标实际概率为 $1/d$，因为非零投影等于 $\sqrt d\ge1$。这个比较只说明引理对于所算方向低估了四倍，不能用一次单方向计算替换统一界。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 矩阵反序给 $\widehat\Sigma^{-1}\preceq4\Sigma^{-1}$，因此参数误差条件协方差至多为 $(4\sigma^2/n)\operatorname{diag}(1,1/100)$。取两个坐标的二次型，分别得到 $4\sigma^2/n$ 与 $\sigma^2/(25n)$。预测分解则给第二坐标乘上总体二阶尺度 $100$，于是两坐标对风险的上界都为 $4\sigma^2/n$，合计 $8\sigma^2/n$。原始参数在第二坐标估得更精细与该坐标可产生更大的预测扰动，是相反的两个因素。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 第一坐标由两次相同设计的响应平均估计，第二坐标由第三次响应除以二估计，故参数误差为
$$
\left((\xi_1+\xi_2)/2,\ \xi_3/2\right)^\top.
$$
其条件均值为零；误差独立使两坐标协方差为零，方差分别为 $\sigma^2/2$ 和 $\sigma^2/4$。新设计的二阶矩为单位矩阵时，预测风险就是该条件协方差的迹，即 $3\sigma^2/4$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 写 $S=(M+M^\mathsf T)/2$、$K=(M-M^\mathsf T)/2$。对实向量，标量 $x^\mathsf TKx$ 的转置为 $x^\mathsf TK^\mathsf Tx=-x^\mathsf TKx$，所以为零；二次型等于 $x^\mathsf TSx$。算子和 Frobenius 两种范数都不因转置改变，再用三角不等式，得 $\|S\|_{\rm op}\le\|M\|_{\rm op}$、$\|S\|_F\le\|M\|_F$。因此对称部分的界可放宽为用 $M$ 的两个范数写出的界。若 $S=0$，二次型恒为零。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 公平符号的平方恒为一，所以二次型恒为 $\sum_i a_{ii}$，中心化后全为零。独立标准正态情形仍有相同均值，但 $\operatorname{Var}(X_i^2)=\mathbb EX_i^4-(\mathbb EX_i^2)^2=3-1=2$。不同坐标平方独立，故二次型方差为 $2\sum_i a_{ii}^2$。同样的尺度上界不保证平方的实际方差相同。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 每块贡献 $X_{2j-1}X_{2j}$，这些乘积是 $m$ 个独立公平符号，故二次型均值为零、方差为 $m$。矩阵的算子范数为 $1/2$，Frobenius 范数平方为 $m/2$，(14.2) 给 $2\exp[-\min(t^2/(320m),t/16)]$。直接用独立符号的次高斯和界得到 $2e^{-t^2/(2m)}$，在这例的有意义阈值上更紧；利用成对交叉项恰好独立这一结构，比套用允许任意稠密矩阵的一般界更省常数。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 记 $\mathbf1$ 为全一向量，令 $A=\mathbf1\mathbf1^\mathsf T/n$。这是秩一正交投影，因此 $\|A\|_{\rm op}=\|A\|_F=1$。但 $X=G\mathbf1$ 导致 $X^\mathsf TAX=nG^2$，所以 $P(|X^\mathsf TAX-n|\ge n/2)=P(|G^2-1|\ge1/2)>0$ 固定不变。若错误地只看每个坐标的标准正态尺度 $K=1$，(14.2) 在 $t=n/2$ 会给一个趋零上界，矛盾；失去的是坐标独立性。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** $\Lambda=\varnothing$ 或 $\{1,2\}$ 时没有跨组项，读数为零。$\Lambda=\{1\}$ 时为 $a_{12}x_1x_2$，$\Lambda=\{2\}$ 时为 $a_{21}x_1x_2=a_{12}x_1x_2$。四种等概率，均值为 $a_{12}x_1x_2/2$，乘四给交叉项 $2a_{12}x_1x_2$。一个坐标不能既在 $\Lambda$ 又在补集，所以 $i=j$ 的边永远不出现；该随机拆分无法复原对角项。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 第一组平方奇异值都是一，能量为 $4$，两个有效秩均为 $4$。第二组平方奇异值为 $(4,1,1)$，能量为 $6$，稳定秩为 $6/4=3/2$，平方份额有效秩为 $6^2/(16+1+1)=2$。后者的能量虽大却更集中；(15.1) 的相对集中证书对它反而较弱。单凭总能量大小不能比较实际探针方差，分布和坐标结构也可能使一般界不是等号。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 两种探针各坐标都中心化、方差为一，两种读数均值都是迹。对公平符号，平方等于一，读数恒等于迹，方差为零。对独立标准高斯，方差为 $2\sum_i a_{ii}^2>0$（非零对角矩阵），因各平方方差为二且独立。迹为零时也如此，例如两个不为零的对角元相互抵消时，符号读数恒零，而高斯读数仍在零两边波动。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 迹为 $8$，二次型为 $8+2\xi_1\xi_2$，故等概率取 $6,10$。方差为 $4$，平均 $16$ 个独立值后方差为 $4/16=1/4$，标准差为 $1/2$。分母 $16$ 来自不同探针之间独立，不能靠重复使用同一支符号向量产生同样的改进。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 代 $\varepsilon=1/10,\delta=1/20$，充分条件为 $m\ge\lceil640\cdot100\log40\rceil=236089$。这是用统一的指数矩常数和半正定迹控制两个矩阵范数后的通用上界，不是必要次数。比如非零对角半正定矩阵，一支符号向量的读数已经精确；若掌握非对角范数，也能用 (15.3) 得到远小于此的保证。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 迹为 $2\eta$，单次读数 $2\eta+2\xi_1\xi_2$ 方差为 $4$，平均 $m$ 次的标准差为 $2/\sqrt m$，与 $\eta$ 无关。它相对迹的比为 $1/(\eta\sqrt m)$，固定 $m$ 时在 $\eta\downarrow0$ 发散。两个特征值 $\eta\pm1$ 一正一负，代数和趋零，而交叉波动未随之变小；这正是半正定条件不能无故去掉的原因。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 对 $\theta>0$，总迹至少是 $e^{\theta\lambda_{\max}(S)}$，即归一化迹至少是 $e^{\theta\lambda_{\max}(S)}/d$。Markov 不等式给 $d e^{-\theta t}\mathbb E\tau(e^{\theta S})$。题中取 $L>0$，则最大指数与归一化迹之比是 $d e^{\theta L}/[e^{\theta L}+d-1]\to d$，因此这个转换的系数不能统一从 $d$ 换成 $1$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $A^2=B^2=I$，$AB=-BA$，故 $(A+B)^2=2I$ 且 $A+B$ 的特征值为 $\pm\sqrt2$，从而 $\operatorname{tr}e^{A+B}=2\cosh\sqrt2$。写 $e^A=\cosh(1)I+\sinh(1)A$，$e^B$ 同样展开，因 $A,B,AB$ 都迹零，直接积的迹为 $2\cosh^2(1)=1+\cosh2$。比较级数，常数和二次项相同，而对每个 $j\ge2$，后者的系数倍数 $2^{2j}$ 严格大于前者的 $2^{j+1}$（同除以 $(2j)!$）。这里迹不等式严格，不能把标量的指数加法恒等式搬过来。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 直接相乘给 $BC=\operatorname{diag}(i,-i)=iA$，所以 $BCA=iI$。三者各自平方为 $I$，且单项及不同两项的乘积都迹零。把三个指数分别写为 $\cosh(1)I+\sinh(1)$ 乘相应矩阵，乘积迹只剩 $2\cosh^3(1)+2i\sinh^3(1)$，虚部为 $2\sinh^3(1)\ne0$。但 $A+B+C$ 是 Hermitian，其指数迹为正实数，不能与这个复数作实数大小比较。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 区间宽度为 $2\rho_k$，所以 $\Pr(\|S\|_{\rm op}\ge t)\le2d\exp[-t^2/(2\sum_k\rho_k^2)]$。若 $0<\delta<1$，取 $t=\sqrt{2\sum_k\rho_k^2\log(2d/\delta)}$，便得到置信度至少 $1-\delta$ 的范数界。全为同一个 $\rho$ 时，对 $\|S/n\|_{\rm op}$ 的界是 $\rho\sqrt{2\log(2d/\delta)/n}$。若全部 $\rho_k=0$，$S$ 恒为零，不必计算概率上界。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** $M_k(\theta)=(e^{\theta A_k}+e^{-\theta A_k})/2=\cosh(\theta A_k)$，其最大特征值是 $\cosh(\theta\|A_k\|_{\rm op})$。由于 $\tanh s\le s$ 对 $s\ge0$，积分得 $\log\cosh s\le s^2/2$，再用偶对称即得所求。用 (16.3) 合并这些标量指数界，得到与宽度取 $2\|A_k\|_{\rm op}$ 的 Hoeffding 界相同的指数，并未保留各 $A_k$ 不同的方差方向。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $S$ 对角元为 $R\varepsilon_j$，故 $\|S\|_{\rm op}=R$、$\mathbb E\operatorname{tr}e^{\theta S}=d\cosh(\theta R)$。每个指数矩 $M_k=I+[\cosh(\theta R)-1]e_ke_k^*$，其对数恰是 $\log\cosh(\theta R)$ 乘同一坐标投影。所有对数加起来是该数乘 $I$，故 (17.1) 在此严格等于真实迹指数矩。相反，(16.3) 先把每个矩阵替换成范数，右边是 $d\cosh(\theta R)^d$；在 $d>1$、$\theta R>0$ 时更大。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 指数 $-\theta t+\sigma^2 b(\theta)$ 的导数为 $-t+(\sigma^2/R)(e^{\theta R}-1)$、二阶导数为正。其最小点是 $\theta=R^{-1}\log(1+Rt/\sigma^2)$。代回得 $-(\sigma^2/R^2)h(Rt/\sigma^2)$。$h(u)=u^2/2+O(u^3)$ 在零点成立；$u\to\infty$ 时 $h(u)\sim u\log u$。故负指数的绝对值小 $t$ 时像 $t^2/(2\sigma^2)$，大 $t$ 时像 $(t/R)\log(Rt/\sigma^2)$；这是上界的指数行为，不是实际尾概率的等价渐近。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** $\|x\|^2=d$，可取 $L=d$。$xx^\mathsf T=d\,e_Je_J^\mathsf T$ 的期望为 $I$，而 $(xx^\mathsf T)^2=d\,xx^\mathsf T$，所以 $\mathbb E(xx^\mathsf T-I)^2=(d-1)I$，推论中的方差矩阵界在此恰为等号。若 $N_j$ 是 $J=j$ 的次数，则 $\widehat\Sigma=(d/n)\operatorname{diag}(N_1,\ldots,N_d)$，范数偏差为 $\max_j|dN_j/n-1|$。不同 $N_j$ 并不独立，因为其和固定为 $n$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 第 $j$ 个固定坐标中的中心化标量和，每一项绝对值至多 $R$，总方差 $v_j=\sum_k\mathbb E|X_k(j,j)|^2$。在这个对角情形 $V$ 的对角元正是这些 $v_j$，且 $\max_jv_j=\sigma^2$。对每个标量和使用方差不超过 $\sigma^2$ 的 Bernstein 界，最后合并 $d$ 个上尾（或 $2d$ 个双侧尾），便得 (17.2)。若对角基随项变化，某一项的第 $j$ 个对角方向与另一项的第 $j$ 个方向未必相同，不能把这些标量和当成 $S$ 的特征值。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 需要 $t^2/[2(\sigma^2+Rt/3)]\ge x$，即 $t^2-(2Rx/3)t-2\sigma^2x\ge0$。最小非负阈值是正根 $Rx/3+\sqrt{2\sigma^2 x+(Rx/3)^2}$。用 $\sqrt{a+b}\le\sqrt a+\sqrt b$ 将它上界为 $\sqrt{2\sigma^2 x}+2Rx/3$。平方根项与线性项在 $x$ 的数量级为 $\sigma^2/R^2$ 时同阶；两项恰相等的点为 $x=9\sigma^2/(2R^2)$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

实际秩是 $1+9=10$，谱范数 $9$，迹 $9+9=18$，故有效秩为二。第十七章在原空间的谱范数界以前置因子 $2d=2000$ 给出；(18.2) 的前置因子是 $4\cdot2=8$，两者指数相同。即使预先把零方差方向去除，只用秩十的空间，上一章的因子仍是 $20$。有效秩的进一步节约来自九个大小为一的特征值没有被当成九个大小为九的特征值。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

左量是 $(e^{2\lambda}-1)+(e^\lambda-1)$，右量是 $\tfrac32(e^{2\lambda}-1)$。以右减左，得
$$
\tfrac12(e^{2\lambda}-1)-(e^\lambda-1)=\tfrac12(e^\lambda-1)^2.
$$
故 $\lambda>0$ 时严格为正，$\lambda=0$ 时恰等号。零特征值对左量没有贡献；剩下的严格不等式来自特征值一处于用于凸弦的两个端点零、二之间。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

$\Sigma=L\operatorname{diag}(p_j)$，且 $(xx^{\mathsf T})^2=Lxx^{\mathsf T}$，故单项方差矩阵为 $L\Sigma-\Sigma^2=L^2\operatorname{diag}(p_j(1-p_j))$。迹为 $L$、谱范数为 $L\max_jp_j$，所以 $r_{\rm eff}(\Sigma)=1/\max_jp_j$。若第 $j$ 个坐标抽到 $N_j$ 次，经验矩阵为对角矩阵 $L\operatorname{diag}(N_j/n)$，于是偏差谱范数为 $L\max_j|N_j/n-p_j|$。各次数之间并不独立，但这不影响给定次数后这个谱范数计算。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

令 $\varepsilon=\eta s$、$r=r_{\rm eff}(\Sigma)$，则 (18.3) 的右边成为 $4r\exp[-n\eta^2s/(2L(1+\eta/3))]$。所以只需
$$
n\ge\frac{2L(1+\eta/3)}{\eta^2s}\log\frac{4r}{\delta}.
$$
代数值给 $(112/3)\log320\simeq215.35$，最小满足这个充分条件的整数为 $216$。这个整数来自尾界，不是宣称更少样本在该模型里必定失败。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

实际有效秩为 $3/2$。$\operatorname{diag}(2,2)$ 支配实际方差，有效秩升到二；$\operatorname{diag}(4,1)$ 也支配实际方差，有效秩降到 $5/4$。后者下降是因为分母谱范数由二放大到四。可是 (18.2) 的指数里恰好也有这个分母，代理谱范数变大使指数衰减变慢。应比较完整的尾界（并保证代理确实支配真实方差），不能只按前置因子挑选。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

由于每条向量恰沿一根基向量，$\Sigma e_j=2^{-j}e_j$。所以谱范数为 $1/2$、迹为 $\sum_{j\ge1}2^{-j}=1$，每个特征值都正，秩为无穷，有效秩为二。又 $\|x\|^2=1$，故
$$
\Pr\{\|\widehat\Sigma-\Sigma\|_{\rm op}\ge\varepsilon\}
\le 8\exp\!\left[-\frac{n\varepsilon^2}{1+2\varepsilon/3}\right].
$$
这条上界在增加用来近似曲线的基向量个数时没有增加维数因子。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$P_mAP_m=P_m$ 是非零正交投影，谱范数为一，所以它的谱范数恰等于 $\|A\|_{\rm op}$。$A-P_mAP_m=I-P_m$ 也是非零正交投影，其范数一直是一，并不趋近零。定理证明只需在逐步扩大的观测子空间上求到更接近全空间的二次型上确界，把超阈事件写成递增并；无需让两个算子在范数下相互接近。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

前一类样本贡献 $e_1e_1^{\mathsf T}$、后一类贡献 $9e_2e_2^{\mathsf T}$，再乘各自 $\|x\|^2$ 才是四阶代理的贡献。故
$$
\Sigma=\operatorname{diag}(3/4,9/4),\qquad
V_4=\operatorname{diag}(3/4,81/4),\qquad Q=21.
$$
$M=2$ 保留第一类，不保留长度为三的第二类，故 $\Sigma_M=\operatorname{diag}(3/4,0)$，偏差范数为 $9/4$。通用上界 $Q/M^2=21/4$ 更大，因为它不读取被丢方向的具体尾部分布。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

此时 $r_{\rm eff}(V_4)=2$、$\delta=8e^{-3}<1$。配平选择
$$
M^2=\sqrt{3\cdot300\cdot2/(2\cdot3)}=10\sqrt3.
$$
平方根项是 $\sqrt{2\cdot1\cdot3/300}=\sqrt2/10$。线性项与偏差项各为 $\sqrt3/15$，故置信半径是 $\sqrt2/10+2\sqrt3/15$。前一项用的是方差代理的谱范数；另两项的配平用四阶代理的迹。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

在 $\Sigma$ 的前 $n+1$ 个特征向量所张成的子空间内，要求 $u$ 逐个正交于这 $n$ 条样本至多给出 $n$ 个独立线性约束，因此有非零解。将其归一化，得到 $\widehat\Sigma u=0$、$\langle u,\Sigma u\rangle\ge\lambda_{n+1}(\Sigma)$，所以以这个单位向量取二次型，
$$
\|\widehat\Sigma-\Sigma\|_{\rm op}\ge
|\langle u,(\widehat\Sigma-\Sigma)u\rangle|
\ge\lambda_{n+1}(\Sigma).
$$
在练习 19.1 中下界为 $2^{-(n+1)}$。这不妨碍误差随 $n$ 变小，却说明不能从有限秩样本矩阵精确恢复无限秩的真矩阵。

</div>

## 第二十章

[返回本章](20_gaussian_ellipsoid_uniform_stretch.md)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$X$ 的条目协方差是 $\langle a,b\rangle\langle w,z\rangle+\|a\|\|b\|=(-2)(-1/2)+2=3$，$Y$ 的是 $\|a\|\|b\|\langle w,z\rangle+\langle a,b\rangle=-1-2=-3$。同一坐标的两种方差相等，第一坐标为 $8$、第二坐标为 $2$，故增量方差分别为 $10-6=4$ 与 $10+6=16$，$Y$ 的比 $X$ 大 $12$。若同一行则 $a=b$，因子 $\|a\|^2-\langle a,a\rangle$ 为零，所有成对的列协方差都相同；这不同于同一行里不同列彼此独立。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

$Au=M\langle e,u\rangle e$，$R=\|Ge\|$ 与 $\|g\|$ 同分布。因 $d\ge2$，$|\langle e,u\rangle|$ 能在 $[0,1]$ 取任意值，故
$$
 D_+=M(R-\theta_n)_+,\qquad
 D_-=M(\theta_n-R)_+,\qquad
 \max(D_+,D_-)=M|R-\theta_n|.
$$
两个单侧期望恰等于 $M E|R-\theta_n|/2\le M/2$。这只随一个长度 $R$ 波动，环境维度不会进入。这里 $r=1$，所有横向方向的真实方差和经验方差均为零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

有 $M=3$、$\operatorname{tr}\Sigma=14$。取 $t=\sqrt{2\log100}$ 使 $2e^{-t^2/2}=0.02$。于是统一伸缩误差不超过 $\sqrt{14}+3(\sqrt{2\log100}+3/2)$。记
$$
 \delta=\frac{\sqrt{14}+3(\sqrt{2\log100}+3/2)}{\sqrt n}.
$$
在同一事件上协方差误差至多 $6\delta+\delta^2$。即使添加任意多个零方差坐标，同一个界也适用，不必先把每维算进一个统一的维数因子。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

$A$ 可逆而 $G$ 有非零核。取其中非零向量 $v$，令 $u=A^{-1}v/\|A^{-1}v\|$，则 $GAu=0$、$Au\ne0$。所以 $\sup_{\|u\|=1}|\|GAu\|/(\sqrt n\|Au\|)-1|\ge1$。另一方面 $r=1+(d-1)\eta^2$，固定 $d$ 只要减小 $\eta$ 就可任意逼近一，秩仍是 $d$。有效秩上的绝对误差界不能直接变成成比例的误差界。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

若原始共同值为 $c$，扰动后二行的值为 $c$ 和 $c+M\gamma$。上极值是 $c+M\gamma_+$，下极值是 $c-M(-\gamma)_+$。两种正部的期望均为 $\int_0^\infty z e^{-z^2/2}\,dz/\sqrt{2\pi}=1/\sqrt{2\pi}$，对期望分别贡献 $+M/\sqrt{2\pi}$ 和 $-M/\sqrt{2\pi}$。单条行扰动都有均值零，但它们不相等，取极值后就不能直接去掉；Jensen 给的两个方向正好都正确。

</div>

## 第二十一章

[返回本章](21_sharp_gaussian_covariance_effective_rank.md)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

$L=1$，$r=\sum_j j^{-2}=\pi^2/6$，所以（21.3）给 $\Theta(n^{-1/2})$。经验二阶矩秩不超过 $n$；在前 $n+1$ 个特征向量张成的空间有单位向量 $u$ 与所有样本正交。于是 $\widehat\Sigma u=0$，且 $\langle u,\Sigma u\rangle\ge(n+1)^{-2}$，得确定下界。这个下界只关心有没有某个第 $n+1$ 档的方向被漏掉，不包含最大方向与许多随机方向的交叉波动，数值远小于真实期望阶。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

取 $X=(2Z,U,V)$，其中三变量独立标准正态。垂直分量为 $2Z(U,V)$，由独立性其长度期望是 $2E|Z|\,E\sqrt{U^2+V^2}$。标准正态的绝对值均值是 $\sqrt{2/\pi}$；后一个半径的密度为 $s e^{-s^2/2}$（$s\ge0$），均值由分部积分为 $\sqrt{\pi/2}$。乘积给 $2$，故期望算子范数误差至少为 $2$（不是声称每个样本都至少有这一误差）。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

正交变换后留下两个中心高斯坐标，平方和的分布为 $\lambda Q$，$Q\sim\chi^2_2$。因此 $S=\lambda Q/2$ 同分布，其均值为 $\lambda$，方差为 $\lambda^2\cdot4/4=\lambda^2$。分母取三得 $\lambda Q/3$，均值 $2\lambda/3$，方差 $4\lambda^2/9$。两者都是同一个残差平方和的函数；残差与变换中的第一坐标独立，故两者都独立于样本均值。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

此时 $L=1$、$r=d_n$。第一种 $x\asymp n^{-1/2}$，期望误差阶是 $n^{-1/4}$，算子范数误差依概率趋零，故所有经验特征值同时依概率靠近一，特别是最小的。第二种 $x=2$，期望误差为常数量级；$d_n>n$ 时经验二阶矩必有零特征值，所以误差至少一，不能一致。这个秩结论只给一侧的误差下界；若取 $d_n\gg n$，仍然只是最小特征值为零，而最大特征值已会让误差达到 $d_n/n$ 的量级。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

令 $t=\sqrt{2\log(2/\alpha)}$、$C=\sqrt r+t+3/2$。（21.2）要求 $2v+v^2\le\varepsilon$，其中 $v=C/\sqrt n$；解二次式可取
$$
 n\ge\left\lceil\frac{C^2}{(\sqrt{1+\varepsilon}-1)^2}\right\rceil .
$$
在所给误差范围里，$v\le\varepsilon/3$ 已经充分，故粗略可取 $n$ 为 $9C^2/\varepsilon^2$ 向上取整，量级为 $(r+\log(1/\alpha))/\varepsilon^2$。当要求的失败概率固定且小于定理中的 $c_0$ 时，由定理的概率下界看到 $r/\varepsilon^2$ 是控制典型量级的正确阶；这里没有从该下界宣称对所有 $\alpha$ 都得到精确最优样本数。未知均值时用 $n-1$ 的无偏估计，将样本数再加一即可。

</div>


## 第二十二章

[返回本章](22_gaussian_johnson_lindenstrauss_and_subspaces.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

对 $Y=\chi_m^2$，上尾指数是 $-m[\varepsilon-\log(1+\varepsilon)]/2$，由最小化 $-m(1+\varepsilon)t-(m/2)\log(1-2t)$ 得到。下尾对 $t<0$ 同样给 $-m[-\varepsilon-\log(1-\varepsilon)]/2$。两个正的方括号至少分别为 $\varepsilon^2/4$ 与 $\varepsilon^2/2$，故总界 $2e^{-m\varepsilon^2/8}$。每行方差为 $\|x\|^2/m$，加 $m$ 项后平方范数期望才等于原平方范数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

若 $e_1,e_2$ 都映成 $u$ 且 $\|u\|=1$，则 $(e_1-e_2)/\sqrt2$ 的像为零，$(e_1+e_2)/\sqrt2$ 的像为 $\sqrt2\,u$，原本两者都是单位向量。遗漏的是两个像之间的非零内积，正是组合长度不能由单根轴长判断的原因。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

对每个空间用失败预算 $\delta/L$，再求并界。足够取 $m\ge32\varepsilon^{-2}[d\log9+\log(2L/\delta)]$。只要 $\varepsilon<1$，下侧范数保证要求限制在线性空间上单射。若空间维数恰为 $d$，而目的空间维数 $m<d$，秩至多 $m$，必有非零核。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

看见 $S$ 后从 $\ker S$ 取一个非零 $v$ 并选 $E=\operatorname{span}\{v\}$，就有 $\|Sv\|^2=0$。每个固定方向的尾界不变；这个方向却是从已发现会失败的核中依结果选出的，不是定理里事前给定的对象。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

每个 $k$ 坐标支撑对应一个 $k$ 维空间，较小支撑都包含在其中。取 $L=\binom nk$ 代入 22.3 的式即可，且 $\log\binom nk\le k\log(en/k)$。若保持两点距离，就改为对差向量保范数，支撑大小至多 $\min(2k,n)$，所以把 $k$ 换成这个量再使用相同并界。只保住各个稀疏向量本身的长度不自动保住其差的长度。

</div>

## 第二十三章

[返回本章](23_gaussian_sketch_least_squares_and_exact_risk.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

目标夹逼给 $11/9$，而正规方程结果给 $1+(1/9)^2=82/81$。后者用 $U^\top r=0$ 将右端的混合内积变成 $(S^\top S-I)$ 的误差，再用 $Uv\perp r$ 让拟合向量误差按平方加到残差。这两处正交性都未被只比较两个目标值的推导使用。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

原解满足 $Ax_*=b$，因此压缩目标也可取零。任何压缩解都满足 $SA(\widehat x-x_*)=0$；单射性先推出 $A(\widehat x-x_*)=0$，再由列满秩得到 $\widehat x=x_*$。没有非零残差要和拟合方向一起控制，因而整个列空间已足够。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

压缩后记列规范成 $M=Su$。直接有 $v=M^\top(Sr)/\|M\|^2$；条件于 $M$，它的方差为 $\|r\|^2/(m\|M\|^2)$。而 $m\|M\|^2\sim\chi_m^2$，倒数均值在 $m>2$ 时是 $1/(m-2)$，故平均超额平方是 $\|r\|^2/(m-2)$。$m=2$ 时卡方密度在零处非零，对倒数积分对数发散（若 $r\ne0$）。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

需要 $d/(m-d-1)\le 1/20$，即 $m\ge21d+1$。这是对 $S$ 的平均控制；例如由 Markov 可以换成某一置信水平的较弱概率上界，不能声称每次压缩都只增加 $5\%$。控制所有方向的高概率界来自另一个论证。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

使用 $\|Ae\|\ge\sigma_{\min}(A)\|e\|$，故系数误差不超过预测误差上界除以 $\sigma_{\min}(A)$。取 $A=\operatorname{diag}(1,\tau)$，$\tau\downarrow0$，误差 $e=(0,1)$ 的系数范数为一而预测范数为 $\tau$，恰达到放大因子 $1/\tau$。压缩保证原表的拟合准确，不会把原表自身的弱方向变得可辨。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$B\sim\operatorname{Beta}(2,3)$。由（24.2），$\operatorname{Var}(Z_x)=2(10-4)/(4(10+2))=1/4$。独立高斯压缩方差为 $2/4=1/2$，二者之比为 $(10-4)/(10+2)=1/2$，即正交压缩的方差只有独立压缩的一半。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$B\sim\operatorname{Beta}(1,1)$，所以在 $[0,1]$ 上均匀，并且 $Z_x=2B$。事件 $Z_x\le1/2$ 等价于 $B\le1/4$，概率 $1/4$；事件 $Z_x\ge3/2$ 等价于 $B\ge3/4$，概率也为 $1/4$。两个端点无原子。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

单方向方差是 $2(6-3)/(3(6+2))=1/4$。对正交方向，$t=0$，因此（24.3）给协方差为 $(1/4)(-1/5)=-1/20$。两方差相同且严格正，所以相关系数即 $-1/5$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$t^2=1/d$ 使（24.3）的协方差恰为零。独立高斯压缩的协方差却是 $2/(kd)>0$。零协方差不能推出独立：例如 $d=2,k=1$，两个方向夹角 $\pi/4$，均匀投影轴角度为 $\theta$ 时，两读数分别为 $Z_x=1+\cos(2\theta)$ 与 $Z_y=1+\sin(2\theta)$。它们均具有正的方差，且中心化后的平方和恒为一。两个绝对中心偏差超过 $0.8$ 的事件各有正概率，却不能同时发生，故不独立。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

令 $v=2(d-k)/(k(d+2))$ 为单项方差。不同正交方向的协方差均等于 $-v/(d-1)$。所以总和的方差为
$$
 sv-\frac{s(s-1)v}{d-1}=sv\frac{d-s}{d-1}.
$$
$s=d$ 时为零，与全部正交方向的读数总和恰为 $d$ 一致。若 $s=1$，得到原单方向方差。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$p=1/2$，故 $D(p\|3/4)=\frac12\log(2/3)+\frac12\log2=\frac12\log(4/3)$。上尾（25.1）为 $\exp(-25\log(4/3))=(3/4)^{25}$。另一方面，$q/p=3/2$，故可由普通（25.2）按 $\eta=1/2$ 给上界 $2e^{-50(1/2)^2/8}=2e^{-25/16}$。前者约为 $0.000753$，后者约为 $0.419$；使用完整维数比例和单侧阈值得到的界在本例更紧。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$k\eta/r=90/(20\cdot10)=9/20<1$，符合互补偏差范围。新的指数绝对值是 $k^2\eta^2/(8r)=8100/(400\cdot80)=81/320$，普通指数绝对值是 $k\eta^2/8=90/(400\cdot8)=9/320$，前者是后者九倍。不过这组参数下，两式中的 $2$ 乘指数都仍大于一，作为概率上界还应截到一；指数改进不代表这个具体偏差已经由这些粗界得到非平凡保证。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

单个子空间的失败概率至多 $2\cdot9^s e^{-k\eta^2/32}$；对 $L$ 个预先指定子空间用并集界，足够取
$$
 k\ge32\eta^{-2}\bigl(s\log9+\log(2L/\alpha)\bigr),
$$
并且 $k<d$ 且为整数（若此条件过强，也可用 $k=d$ 直接正交保距）。若最大子空间有维数 $s_0$ 且 $k<s_0$，任何线性映射到 $k$ 维都在该子空间有非零核；该方向的平方长度被映成零，不可能满足误差小于一的保证。因此维数下界至少为 $s_0$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$Y$ 是一个两个坐标独立标准正态的列向量，且几乎处处不为零。$YY^\top$ 在其方向上的特征值为 $\|Y\|^2$，在正交方向上的特征值为零。因此极限 $I_2-YY^\top$ 的两个特征值为 $1-\|Y\|^2$ 与 $1$。前者分布为 $1-\chi_2^2$，后者恒为一；即使二维子空间的维数保持不变，这也不是逐元素独立高斯噪声。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

极限是 $W=3-\chi_3^2$，均值零、方差六。对任意标准正态 $N$，$(N^2-1)$ 均值零、方差二，三阶中心矩 $\mathbb E(N^2-1)^3=15-9+3-1=8$。三个这样的独立项求和，第三矩只有单项的三阶贡献，等于二十四；取负号后 $\mathbb EW^3=-24$。任何中心正态的第三矩都为零（而且其支撑不受有限上界限制），故该极限不可能是中心正态。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$\Sigma_2=\operatorname{diag}(2,1)$，尾部平方能量五；$\Omega_1=1,\Omega_2=(1,0)^\top$，第二项平方为四，故上界九。$Y=(3,2,0)^\top$，归一化后投影矩阵 $P=YY^\top/13$。残差平方为 $\operatorname{tr}(A^\top A)-\operatorname{tr}(A^\top PA)=14-(3^4+2^4)/13=14-97/13=85/13$，约 $6.54$，确实小于九。定理 26.1 的确定性部分不要求高斯输入的列数满足期望界的条件。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$r=4,s=3$，引理 26.2 给 $4/(3-1)=2$。改为 $4\times5$ 时 $s=1$，逆 Gram 对角元对应自由度 $s+1=2$ 的逆卡方，期望发散，故伪逆平方 Frobenius 范数的期望无穷大。两矩阵都几乎必然行满秩，区分是否存在逆矩十分重要。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

要求 $1+20/(s-1)\le1.5$，即 $s-1\ge40$，最小整数 $s=41$，总列数 $r+s=61$。该近似的秩至多六十一，而不是二十；其误差以最佳秩二十的尾能量作为比较基准。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

$\rho=1/2,r/(s-1)=1$，故附加系数对三个 $q$ 依次为 $1,1/16,1/256$；总误差因子相应为 $2,1+1/16,1+1/256$。每多一次幂迭代增加一次 $A^\top$ 和一次 $A$ 对输入列块的作用，实践中还要考虑中间正交化。只有当谱间隔存在，确定界才保证额外项按该比例缩小。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

令 $E=\|(I-P_Y)A\|_{\mathrm F}^2\ge0$、$U=(1+r/(s-1))\sum_{j>r}\sigma_j^2$。由（26.3）$\mathbb EE\le U$。若 $U>0$，Markov 给 $P(E>U/\delta)\le\delta$；$U=0$ 时 $E=0$ 几乎必然。概率界控制的是随机值域投影 $P_YA$ 的误差，其秩至多 $r+s$，并未证明严格截断到 $r$ 后也保持同样上界。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

对独立公平符号 $\varepsilon_1,\varepsilon_2$，二次型为 $4+2\varepsilon_1\varepsilon_2$，故等概率取二和六。均值四即迹，方差四；由（27.1）也得到 $2(1^2+1^2)=4$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$Q=(1,0)^\top$，精算迹为二；$B=(I-P)A(I-P)=\operatorname{diag}(0,2)$，对任意符号向量二次型恒为二。故估计恒为四、方差零。此 $P$ 与 $A$ 不交换，因为 $PA$ 保留第一行、$AP$ 保留第一列，二者不同。迹恒等式只用循环性及投影幂等性，仍精确成立。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

设每个正特征值为 $c>0$。总迹 $\tau=2rc$，去掉前 $r$ 后还有 $r$ 个值为 $c$，其平方和 $rc^2$。而 $\tau^2/(4r)=4r^2c^2/(4r)=rc^2$，故（27.4）恰取等号。即便目标谱完全平坦到第 $2r$ 个，此界仍适用。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

$r=l=\lceil2/0.1\rceil=20$，$s=r+1=21$，一次最多 $2(r+s)+l=102$ 次乘法。中位数复本要求 $M\ge\log100/\log(2/\sqrt3)\approx32.02$，故最少奇数 $M=33$，最多 $33\cdot102=3366$ 次乘法。若维数较小，直接求迹可能更省；这个数是给定高概率界下的保守统一预算。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

取 $A=\operatorname{diag}(1,-1)$，迹零但 Frobenius 平方为二；更换为相似的非对角对称矩阵，例如 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，两个符号探针的二次型甚至取 $\pm2$。总迹中的正负谱可以完全相消，不能用 $\tau^2$ 控制谱尾平方和，且除以迹的相对误差本身无定义。因此（27.5）的半正定和正迹前提都不能省略。

</div>
