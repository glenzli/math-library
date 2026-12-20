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
