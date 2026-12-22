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
