# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 差向量为 $Q_a-P=(a,a(a-2))$。由定义 1.1，
$$
I(P,Q_a)=a^2-a^2(a-2)^2
=a^2(a-1)(3-a).
$$
当 $a=0$ 时，差向量是零向量，不归入定义 1.3 的三类。当 $a\ne0$ 时，差向量的第一分量不为零，且 $a^2>0$，所以只需看 $(a-1)(3-a)$ 的符号。两因子在 $1<a<3$ 时都为正，在 $a<1$ 或 $a>3$ 时异号，在 $a=1,3$ 时乘积为零。因此：

- 类时：$1<a<3$；
- 类空：$a<1$ 且 $a\ne0$，或 $a>3$；
- 类光：$a=1$ 或 $a=3$；
- 零向量：$a=0$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 写 $v=(s,y)$。由定义 1.1，$v\in u^\perp$ 当且仅当 $ts-xy=0$。若 $t\ne0$，这个方程给出 $s=xy/t$，即 $v=(y/t)(x,t)$。若 $t=0$，由 $u\ne0$ 知 $x\ne0$；方程便要求 $y=0$，这时 $v=(s/x)(x,0)$。反过来，对任意实数 $\lambda$，都有 $B(u,\lambda(x,t))=\lambda(tx-xt)=0$。所以
$$
u^\perp=\{\lambda(x,t):\lambda\in\mathbb R\}.
$$

若 $v=\lambda(x,t)$ 非零，则 $\lambda\ne0$，而
$$
q(v)=\lambda^2(x^2-t^2)=-\lambda^2 q(u).
$$
按定义 1.3，$u$ 类时时，$u^\perp$ 中的非零向量都类空；$u$ 类空时，它们都类时；$u$ 类光时，它们都类光。

若 $u$ 类光，则 $B(u,u)=0$，所以 $u$ 属于 $u^\perp$。由于 $u^\perp$ 是由非零向量 $(x,t)$ 张成的直线，其中的非零向量 $u$ 也张成同一条直线。反过来，若 $u^\perp=\mathbb R u$，则 $u\in u^\perp$，故 $q(u)=B(u,u)=0$。由 $u\ne0$ 知它类光。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 按定义 1.7，boost 矩阵第一行的两项之和为 $e^\eta$，两项之差为 $e^{-\eta}$。反过来，知道这两个数，就能通过半和与半差恢复该行，而这两项也决定了第二行。

对于 $M$，第一行的和为 $2$，差为 $1/2$，所以 $M=B_{\log 2}$。对于 $N$，第一行的和为 $1/3$，差为 $3$，所以 $N=B_{\log(1/3)}$。由命题 1.10 及实指数律，
$$
MN=B_{\log 2+\log(1/3)}=B_{\log(2/3)}.
$$
将 $e^\eta=2/3$、$e^{-\eta}=3/2$ 代入定义 1.7，得到
$$
MN=\frac1{12}\begin{pmatrix}13&-5\\-5&13\end{pmatrix}.
$$
由同一命题，逆矩阵的参数为 $-\log(2/3)$。这使指数定义中的两个指数值互换，半和不变，半差变号。因此
$$
(MN)^{-1}=\frac1{12}\begin{pmatrix}13&5\\5&13\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $p=t+x$、$m=t-x$。由 $t>|x|$ 知 $p,m$ 都严格为正。变换后的空间分量为零，当且仅当变换后的两个零坐标相等。由命题 1.8，这等价于
$$
e^\eta p=e^{-\eta}m,\qquad\text{即}\qquad e^{2\eta}=\frac{m}{p}.
$$
实指数函数从 $\mathbb R$ 严格递增地取遍正数，因此这个方程恰有一个解：
$$
\eta=\frac12\log\frac{t-x}{t+x}.
$$
设此时两个零坐标的共同值为 $r$。它们都为正，且 $r^2=(e^\eta p)(e^{-\eta}m)=pm=t^2-x^2$。时间分量是两个零坐标的半和，故
$$
B_\eta v=\bigl(\sqrt{t^2-x^2},\,0\bigr).
$$

若 $v$ 类空或类光，则按定义 1.3 有 $v\ne0$ 且 $q(v)\le0$。命题 1.8 保证 $B_\eta$ 可逆并保持 $q$。若 $B_\eta v=(t',0)$，可逆性要求 $t'\ne0$，于是 $q(B_\eta v)=(t')^2>0$，与 $q(v)\le0$ 矛盾。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 若 $L$ 的标准矩阵为 $B_\eta$，则由命题 1.8，$\det L=1$。由定义 1.7，$L(1,0)$ 的第一分量为 $\cosh\eta$，它是两个正数的平均值，因而为正。

反过来，设 $\det L=1$，且 $L(1,0)=(a,b)$，其中 $a>0$。由于 $L$ 按定义 1.7 保持 $q$，有 $a^2-b^2=1$，故 $a>|b|$。取 $\eta=\log(a+b)$，则
$$
a+b=e^\eta,\qquad a-b=\frac1{a+b}=e^{-\eta}.
$$
相加、相减可得 $a=\cosh\eta$、$b=\sinh\eta$。

由命题 1.8，$L$ 保持双线性型 $B$，而 $B((1,0),(0,1))=0$。所以 $L(0,1)$ 与 $(a,b)$ 的配对为零。由练习 1.2 的结论，$L(0,1)=\lambda(b,a)$，其中 $\lambda\in\mathbb R$。这时
$$
1=\det L=\det\begin{pmatrix}a&\lambda b\\ b&\lambda a\end{pmatrix}
=\lambda(a^2-b^2)=\lambda.
$$
于是第二列是 $(b,a)$，两列共同给出 $B_\eta$。参数由第一列唯一确定，因为它必须满足 $e^\eta=a+b$。

最后，$(t,x)\mapsto(t,-x)$ 与 $(t,x)\mapsto(-t,-x)$ 都是可逆线性映射，且改变分量符号不改变 $t^2-x^2$，所以都是 Lorentz 变换。前者把 $(1,0)$ 送到 $(1,0)$，但行列式为 $-1$；后者的行列式为 $1$，但把 $(1,0)$ 送到 $(-1,0)$。它们分别说明两个条件都不能省略。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** $\gamma'(s)=(2,1)$，因此由定义 2.2，
$$
\tau(\gamma)=\int_0^1\sqrt{4-1}\,ds=\sqrt{3}.
$$
而 $\widetilde\gamma(u)=(2u^2,u^2)$，导数为 $(4u,2u)$，在 $0<u<1$ 时未来指向类时，故
$$
\tau(\widetilde\gamma)=\int_0^1 2\sqrt{3}\,u\,du=\sqrt{3}.
$$
参数映射 $u\mapsto u^2$ 是 $[0,1]$ 到自身的严格递增 $C^1$ 双射，在开区间上有正导数。命题 2.4 不要求端点处导数非零，所以适用。

反向取参得到的曲线导数为 $(-2,-1)$。它仍是类时的，但时间分量为负，不满足定义 2.1 的未来指向条件。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** $\gamma'(s)=(1,s/2)$，而 $|s/2|\le 1/2<1$，故满足定义 2.1。由定义 2.2，并令 $s=2\sin\theta$，
$$
\begin{aligned}
\tau(\gamma)
&=\int_0^1\sqrt{1-s^2/4}\,ds
=2\int_0^{\pi/6}\cos^2\theta\,d\theta\\
&=\left[\theta+\tfrac12\sin(2\theta)\right]_0^{\pi/6}
=\frac{\pi}{6}+\frac{\sqrt{3}}{4}.
\end{aligned}
$$
端点位移为 $(1,\tfrac14)$，是未来指向类时向量，直线段的固有时为 $\sqrt{15}/4$。定理 2.7 的取等条件要求坐标速度在每个开段恒为 $1/4$，而本题的坐标速度为 $s/2$，不是常数。因此曲线的固有时严格小于 $\sqrt{15}/4$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对任意向量 $(h,k)$，记 $(H,K)=L_\beta(h,k)$。则
$$
H+K=\lambda(1-\beta)(h+k),\qquad
H-K=\lambda(1+\beta)(h-k).
$$
两式相乘，由 $\lambda^2(1-\beta^2)=1$，得 $H^2-K^2=h^2-k^2$，所以 $L_\beta$ 保持 $q$。

若 $h>|k|$，则 $h+k$ 和 $h-k$ 都为正。由于 $\lambda>0$ 且 $1\pm\beta>0$，$H+K$ 和 $H-K$ 也都为正，即 $H>|K|$。所以 $L_\beta$ 也保时向，命题 2.5 适用。

仅保持 $q$ 不够。例如 $L=-I$ 保持 $q$，却把未来指向类时向量 $(1,0)$ 送到过去指向类时向量 $(-1,0)$。它将曲线 $(s,0)$（$0\le s\le 1$）送到 $(-s,0)$，后者不是未来指向的。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由命题 2.6，曲线的 $t$ 严格递增，因此它经过 $P$ 只有一次。在对应参数处加入分点，把曲线拆成从 $A$ 到 $P$ 和从 $P$ 到 $B$ 的两条曲线。由定义 2.2，两部分的固有时相加就是原曲线的固有时。

两段的端点位移分别为 $(2,1)$ 和 $(3,-1)$，均未来指向类时。对两段分别应用定理 2.7，得到总固有时的上界
$$
\sqrt{2^2-1^2}+\sqrt{3^2-(-1)^2}=\sqrt{3}+2\sqrt{2}.
$$
折线 $A\to P\to B$ 达到该值。总和要取等，每一段都必须达到各自的上界，故所有取等曲线都沿这条折线正向行进，参数刻度可以不同。

不要求经过 $P$ 时，端点位移为 $(5,0)$，最大固有时为 $5$，由直线段达到。$P$ 不在这条直线段上，故由定理 2.7 的等号条件，$\sqrt{3}+2\sqrt{2}<5$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $T=t_B-t_A$、$Y=x_B-x_A$，并令 $M=\sqrt{T^2-Y^2}$。由定义 2.2，固有时严格为正；由定理 2.7，固有时不超过 $M$，且正向直线段达到 $M$。

任取 $0<\eta<M$，令
$$
r=\sqrt{1-(\eta/T)^2}.
$$
因为 $\eta>0$，所以 $r<1$；因为 $\eta^2<T^2-Y^2$，所以 $r>|Y|/T$。特别地，$r>0$。取两段的坐标时长为
$$
d_+=\frac{T+Y/r}{2},\qquad d_-=\frac{T-Y/r}{2}.
$$
二者都严格为正。用坐标时间作参数，从 $A$ 出发，先以空间斜率 $r$ 走 $d_+$，再以空间斜率 $-r$ 走 $d_-$。总坐标时长为 $T$，总空间位移为 $r(d_+-d_-)=Y$，因此终点是 $B$。两段都满足 $1>r$，故得到一条符合定义 2.1 的折线。

两段的固有时被积函数都是 $\sqrt{1-r^2}$，所以总固有时为 $(d_++d_-)\sqrt{1-r^2}=\eta$。因此全部可能值恰为 $(0,M]$。最大值 $M$ 可以取到，下确界是 $0$，但没有最小值。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 以 $Q_i$ 减 $P$，由式 (3.1) 得 $c\Delta t'=\gamma(c\Delta t-\beta\Delta x)$。由于 $\gamma>0$，只需判断括号中的量。

- 对 $Q_1$，括号中的量为 $(2-5\beta)\,\mathrm{m}$。它仅在 $\beta=2/5$ 时为零，所以同时所需的速度为 $v=2c/5$。在 $2c/5<v<c$ 时，它为负，$Q_1$ 早于 $P$；在 $-c<v<2c/5$ 时，$Q_1$ 晚于 $P$。
- 对 $Q_2$，括号中的量为 $3(1+\beta)\,\mathrm{m}$。因 $\beta>-1$，它总为正，故没有允许的同时速度，$Q_2$ 总晚于 $P$。这属于命题 3.2 中 $|c\Delta t|=|\Delta x|$ 的边界情形。
- 对 $Q_3$，括号中的量为 $(4-2\beta)\,\mathrm{m}$。因 $\beta<1$，它大于 $2\,\mathrm{m}$，故也没有允许的同时速度，$Q_3$ 总晚于 $P$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $A,B$ 是在 $S$ 中同时选取的端点事件，且顺序为左端到右端。由命题 3.5 的式 (3.3)，
$$
\frac{L_0}{\gamma}=8\,\mathrm{m},
\qquad
-\beta L_0=-6\,\mathrm{m}.
$$
因此 $\beta L_0=6\,\mathrm{m}$，并且
$$
L_0^2=\left(\frac{L_0}{\gamma}\right)^2+(\beta L_0)^2
=100\,\mathrm{m}^2,
$$
其中用到了 $\gamma^{-2}=1-\beta^2$。测得的长度非零，所以 $L_0>0$，只能取 $L_0=10\,\mathrm{m}$。再由 $\beta L_0=6\,\mathrm{m}$ 得 $v=3c/5$。这个速度满足 $|v|<c$；代回得 $\gamma=5/4$，长度与有向时差均符合题设。因此解存在且唯一。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 设 $d=vL_0/c^2$，它有时间单位，也可能为负。两系有共同零事件，故可将逆变换 (3.2) 用于坐标本身。在左端 $x'=0$，有 $t=\gamma t'$，所以左端记录覆盖的 $S$ 时段为 $[0,\gamma T]$。在右端 $x'=L_0$，有 $t=\gamma(t'+d)$，所以右端记录覆盖 $[\gamma d,\gamma(T+d)]$。两式都随 $t'$ 严格增加，因此在各自区间内，每个 $S$ 时刻都恰好对应一条该端的记录。

可配对的时刻恰为这两个闭区间的交集。其下界为 $\gamma\max(0,d)$，上界为 $\gamma[T+\min(0,d)]$，上界减去下界为 $\gamma(T-|d|)$。所以：

- 若 $T<|d|$，完全配不出。
- 若 $T=|d|$，只有 $t=\gamma\max(0,d)$ 可用，包括 $v=0$ 且 $T=0$ 的情形。
- 若 $T>|d|$，可用时刻构成闭区间 $[\gamma\max(0,d),\,\gamma(T+\min(0,d))]$。

凡能配出，所取事件都满足 $\Delta t=0$ 和 $\Delta x'=L_0$。按式 (3.1)，$\Delta x'= \gamma\Delta x$，故按定义 3.4 得到的长度是 $L_0/\gamma$。记录的限制只改变哪些时刻可以量，不改变这些时刻量出的长度。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 两次截取都使用 $O$ 作为两根杆的左端事件。在 $S$ 中，站台杆右端在 $x=D$；列车杆在 $S'$ 中静止，静长为 $D$，按命题 3.5，它在 $S$ 的 $t=0$ 截面上长 $D/\gamma$，故其右端在 $x=D/\gamma$。站台杆伸得更远，相差 $D(1-1/\gamma)$。

在 $S'$ 中，列车杆右端在 $x'=D$；站台杆相对于 $S'$ 的速度为 $-v$，由式 (3.2) 可得。再用命题 3.5，站台杆在 $S'$ 的 $t'=0$ 截面上长 $D/\gamma$，其右端在 $x'=D/\gamma$。这次是列车杆伸得更远，相差仍为 $D(1-1/\gamma)$。

因为 $D>0$ 且 $v\ne 0$，第一对右端事件在 $S$ 中同时而异地。按命题 3.2，它们在 $S'$ 中不同时。因此它们不可能也是第二次比较所用的那一对事件。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。**

1. 钟固定在 $x'=0$，由式 (3.1) 及共同零事件的约定，其世界线在 $S$ 中为 $x=vt$。故 $t(P)=0$，$t(Q)=D/v$，坐标时差为 $D/v$。$P,Q$ 是同一只惯性钟先后经过的事件，满足命题 3.7 的条件。由式 (3.5)，这只钟积累的固有时是
   $$
   \Delta\tau=\frac{D}{\gamma v}.
   $$
2. $R$ 在第二个标记上，故 $x(R)=D$；它与 $P$ 在 $S'$ 中同时，故 $t'(R)=0$。将这两个条件代入式 (3.1)，先得到唯一的 $S$ 时刻 $t(R)=vD/c^2$，再得到
   $$
   x'(R)=\gamma\left(D-\frac{v^2D}{c^2}\right)=\frac{D}{\gamma}.
   $$
   因为 $v^2<c^2$，所以 $t(R)<D/v=t(Q)$，$R$ 与 $Q$ 不是同一事件。按定义 3.4，在 $S'$ 中量标记间距要选同时的 $P,R$，所得间距为 $D/\gamma$。而 $P,Q$ 是钟在同一位置 $x'=0$ 的两次经过；它们的空间坐标差为零，说的是钟没有离开 $S'$ 的原点，并不是两个标记在那里重合。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 由定义 4.1，$\beta=-3/5$，$\gamma=5/4$。由定义 4.2，
$$
\eta=\frac12\ln\frac{1-3/5}{1+3/5}=-\ln 2.
$$
代入定义 4.1 的变换公式：
$$
T'=\frac54\left(5L+\frac35L\right)=7L,\qquad
x'=\frac54\left(L+\frac35\cdot5L\right)=5L.
$$
按命题 4.5，把同轴参数反号就得到逆变换。因此从 $(7L,5L)$ 换回去得到
$$
T=\frac54\left(7L-\frac35\cdot5L\right)=5L,\qquad
x=\frac54\left(5L-\frac35\cdot7L\right)=L.
$$
这与给定的事件坐标一致。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 记 $\eta_{j|i}$ 为 $S_j$ 相对 $S_i$ 的快度。由定义 4.2，
$$
\eta_{1|0}=\ln 2,\qquad
\eta_{2|0}=\frac12\ln\frac{1+5/13}{1-5/13}=\ln\frac32.
$$
三系满足命题 4.5 的同轴条件。从 $S_0$ 经 $S_1$ 换到 $S_2$，有 $\eta_{2|0}=\eta_{1|0}+\eta_{2|1}$，所以
$$
\eta_{2|1}=\ln\frac34.
$$
由命题 4.4 和定义 4.3，
$$
\beta_{2|1}=\frac{(3/4)^2-1}{(3/4)^2+1}=-\frac7{25},
\qquad v_{2|1}=-\frac7{25}c.
$$
负号表示 $S_2$ 在 $S_1$ 中沿负轴运动，尽管两者在 $S_0$ 中都沿正轴运动。直接相减给出 $(5/13-3/5)c=-14c/65$，方向相同，但大小不对。复合中可直接相减的是这里的两个快度，而不是两个地面速度读数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 钟在 $S$ 中匀速运动，且 $|v|<c$，所以两事件之间是未来指向的直线类时段，$\Delta t>0$。把[第二章](02_timelike_curves_and_proper_time.md)定义 2.2 对直线段的公式恢复量纲：时间坐标乘以 $c$ 变成长度，故
$$
c\Delta\tau=\sqrt{(c\Delta t)^2-(\Delta x)^2}.
$$
置 $\beta=v/c$。由 $\Delta x=v\Delta t=\beta c\Delta t$，
$$
U=\frac{(1,\beta)}{\sqrt{1-\beta^2}}
=(\gamma,\gamma\beta)=(\cosh\eta,\sinh\eta),
$$
最后一步用的是命题 4.4。

反过来，若 $u_0>0$ 且 $u_0^2-u_1^2=1$，取 $\beta=u_1/u_0$。条件给出 $|\beta|<1$ 和 $1-\beta^2=1/u_0^2$，故 $\gamma=u_0$，$\gamma\beta=u_1$。命题 4.4 给出相应的快度。若另一个快度也表示此二元组，它的双曲正切必为同一个比值 $u_1/u_0$；由命题 4.4 的一一对应，它只能是同一个快度。

去掉 $u_0>0$ 后，$(-1,0)$ 满足平方之差为 $1$，却不能写成 $(\cosh\eta,\sinh\eta)$，因为实数的双曲余弦始终为正。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 每一步的 $\beta$ 都是 $1/3$。由定义 4.2，每一步的快度为 $\tfrac12\ln 2$。第零个系相对自身的快度为零，且命题 4.5 对每一步都适用。因此逐步相加得到 $\eta_n=\tfrac n2\ln 2$。由命题 4.4，
$$
v_n=c\tanh\eta_n=c\frac{2^n-1}{2^n+1}.
$$
所求不等式等价于
$$
\frac{2}{2^n+1}<\frac1{100},
\qquad\text{即}\qquad 2^n>199.
$$
因为 $2^7=128<199<256=2^8$，且 $2^n$ 随 $n$ 严格递增，最小的 $n$ 是 $8$。

又因为 $c-v_n=2c/(2^n+1)$，所以 $v_n$ 趋于 $c$。但由 4.2 节的光线坐标公式，总变换的 $q$ 倍率为 $e^{\eta_n}=2^{n/2}$。它使任何一个固定的非零 $q$ 分量的绝对值趋于无穷，因此变换矩阵没有有限极限。速度读数有极限，不等于存在一个以该速度运动的极限惯性系。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 取轨迹上两个事件，使 $\Delta T>0$。它们满足 $\Delta x=\beta_u\Delta T$。用定义 4.1 的矩阵变换坐标差，得到
$$
\Delta T'=\gamma(1-\beta\beta_u)\Delta T,\qquad
\Delta x'=\gamma(\beta_u-\beta)\Delta T.
$$
因为 $|\beta\beta_u|\le|\beta|<1$，所以 $1-\beta\beta_u>0$，也就有 $\Delta T'>0$。于是
$$
\beta'_u=\frac{\Delta x'}{\Delta T'}
=\frac{\beta_u-\beta}{1-\beta\beta_u},\qquad
u'=c\beta'_u.
$$

$u'=u$ 等价于 $\beta'_u=\beta_u$。乘以正的分母并整理，得到 $\beta(1-\beta_u^2)=0$。若 $\beta\ne0$，恰有 $\beta_u=\pm1$，即两条光线的速度 $u=\pm c$ 不变。若 $\beta=0$，变换是恒等变换，所有 $u\in[-c,c]$ 都不变。

最后，若 $|\beta_u|<1$，则
$$
1+\beta'_u=\frac{(1+\beta_u)(1-\beta)}{1-\beta\beta_u}>0,\qquad
1-\beta'_u=\frac{(1-\beta_u)(1+\beta)}{1-\beta\beta_u}>0.
$$
因而 $|\beta'_u|<1$，可以使用定义 4.2。将两式相除后取自然对数的一半，得到
$$
\eta(\beta'_u)
=\frac12\ln\frac{1+\beta_u}{1-\beta_u}
 -\frac12\ln\frac{1+\beta}{1-\beta}
=\eta(\beta_u)-\eta(\beta).
$$
这里减去的是新参考系相对旧参考系的快度。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 初始快度为
$$
\eta_0=\operatorname{artanh}(3/5)=\ln 2,\qquad
\sinh\eta_0=\frac34,\qquad \cosh\eta_0=\frac54.
$$
将常数 $-a$ 代入命题 5.3 的积分公式，得到
$$
\eta=\ln2-\frac{a\tau}{c},\qquad
t=\frac{c}{a}\left(\frac34-\sinh\eta\right),\qquad
x=\frac{c^2}{a}\left(\frac54-\cosh\eta\right).
$$
因为 $v=c\tanh\eta$，静止恰发生在 $\eta=0$。快度严格递减，只经过零一次。此时
$$
\tau=\frac{c}{a}\ln2,\qquad
t=\frac{3c}{4a},\qquad x=\frac{c^2}{4a}.
$$
返回 $x=0$ 要求 $\cosh\eta=\cosh\eta_0$。由于 $\cosh$ 是偶函数，且在非负半轴上严格递增，只有 $\eta=\eta_0$ 和 $\eta=-\eta_0$ 两个解。前者是起点，后者是唯一一次返回。此时
$$
\tau=\frac{2c}{a}\ln2,\qquad
t=\frac{3c}{2a},\qquad v=-\frac{3c}{5}.
$$

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 类时条件是 $|bt|<c$，所以从 $t=0$ 起的最大范围是 $0\le t<c/b$，不包含右端。由命题 5.2，
$$
\alpha(t)=\gamma^3 b
=\frac{b}{\bigl(1-b^2t^2/c^2\bigr)^{3/2}}.
$$
它不恒定，而且在右端发散。尽管如此，车钟走过的时间是有限的。按[第二章](02_timelike_curves_and_proper_time.md)中未来指向类时曲线的固有时公式，
$$
\tau_*=\int_0^{c/b}\sqrt{1-b^2t^2/c^2}\,dt
=\frac{c}{b}\int_0^1\sqrt{1-u^2}\,du
=\frac{\pi c}{4b}.
$$
最后一步用 $u=\sin\phi$，所得积分为 $\int_0^{\pi/2}\cos^2\phi\,d\phi=\pi/4$。

不能作题设的类时延拓。若有一条 $C^1$ 未来指向类时延拓，其在端点处的切向量具有严格为正的时间分量，因而仍可在端点附近用 $t$ 作参数，且 $dx/dt$ 在端点连续。但原曲线的 $dx/dt$ 从左侧趋于 $c$，所以连续性会迫使端点切向量为类光，而非类时。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $\eta_i=\operatorname{artanh}(v_i/c)$，其中 $i=0,1$。所求充要条件为
$$
\frac{L}{cT}=\tanh\!\left(\frac{\eta_0+\eta_1}{2}\right).
$$

先设 $\eta_1\ne\eta_0$。如果所求运动存在，经过的固有时 $\Delta\tau$ 为正，由命题 5.2 得 $\eta_1-\eta_0=a\Delta\tau/c$，所以 $a\ne0$。命题 5.3 给出
$$
T=\frac{c}{a}(\sinh\eta_1-\sinh\eta_0),\qquad
L=\frac{c^2}{a}(\cosh\eta_1-\cosh\eta_0).
$$
令 $m=(\eta_1+\eta_0)/2$、$d=(\eta_1-\eta_0)/2$。两式中的双曲函数之差分别为 $2\cosh m\,\sinh d$ 和 $2\sinh m\,\sinh d$；相除即得所述条件。同时，候选加速度和固有时只能是
$$
a=\frac{c}{T}(\sinh\eta_1-\sinh\eta_0),\qquad
\Delta\tau=\frac{c(\eta_1-\eta_0)}{a}.
$$
反过来，若条件成立，取上式的 $a$ 和 $\Delta\tau$。由 $\sinh$ 严格递增可知 $\Delta\tau>0$。用初值 $(0,0,v_0)$ 和这个 $a$ 在命题 5.3 中构造曲线；当 $\tau=\Delta\tau$ 时，快度为 $\eta_1$，时间为 $T$，位置由充要条件恰为 $L$。同一命题也保证从这些初值出发的解唯一。

若 $\eta_1=\eta_0$，由于 $\Delta\tau>0$，快度关系迫使 $a=0$。唯一可能的运动是 $x=v_0t$，因此恰在 $L=v_0T$ 时存在，这仍是上面的条件。此时 $\Delta\tau=T/\cosh\eta_0$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 按命题 5.2，有
$$
\alpha(\tau)=\frac{ck}{T+\tau}.
$$
对每个 $k>0$，快度都趋于正无穷，故 $v=c\tanh\eta$ 趋于 $c$。但是，两个用于判断信号的量并不都以同样的方式增长。由 5.1 节的速度分量式，
$$
p'=c e^{-\eta}=c(1+\tau/T)^{-k},\qquad
q'=c e^\eta=c(1+\tau/T)^k.
$$
因此 $q(\tau)\ge c\tau$，必趋于正无穷。由 $p(0)=0$，
$$
p(\tau)=
\begin{cases}
\displaystyle \frac{cT}{1-k}\bigl((1+\tau/T)^{1-k}-1\bigr),& k\ne1,\\[4pt]
cT\ln(1+\tau/T),& k=1.
\end{cases}
$$
当 $0<k\le1$ 时，$p$ 也趋于正无穷。对每个事件 $E$，可取有限的 $\tau$ 使 $p(\tau)>p_E$、$q(\tau)>q_E$，再用命题 5.5 证明中的未来指向直线段送达。

当 $k>1$ 时，$p$ 严格递增到有限极限 $cT/(k-1)$，但从不取到该值。若 $p_E\ge cT/(k-1)$，未来信号不能减小 $p$，所以无法到达。若 $p_E<cT/(k-1)$，则可以在有限的 $\tau$ 同时使 $p(\tau)>p_E$、$q(\tau)>q_E$，仍可送达。故这一情形的接收范围恰是 $p_E<cT/(k-1)$。可见，速度趋近光速本身不足以判断是否存在接收界线。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 若往返可行，去程上 $q$ 不减，故 $q_E\ge q(\tau_-)>0$；回程上 $p$ 不减，故 $p_E\le p(\tau_+)<0$。这是必要条件。

反过来，设 $p_E<0<q_E$。根据 5.4 节中 $\Gamma$ 的指数式，两条经过 $E$ 的光线 $p=p_E$、$q=q_E$ 分别与 $\Gamma$ 相交于唯一的固有时
$$
\tau_p=\frac{R}{c}\ln\frac{R}{-p_E},\qquad
\tau_q=\frac{R}{c}\ln\frac{q_E}{R}.
$$
两时刻不同，否则同一观察者事件同时具有 $p_E,q_E$，也就是 $E$ 本身在 $\Gamma$ 上。若 $\tau_p<\tau_q$，则 $q(\tau_p)<q_E$，所以第一段沿 $p=p_E$ 从 $\Gamma(\tau_p)$ 向未来到 $E$；又有 $p(\tau_q)>p_E$，所以第二段沿 $q=q_E$ 向未来回到 $\Gamma(\tau_q)$。若 $\tau_q<\tau_p$，则 $p(\tau_q)<p_E$、$q(\tau_p)>q_E$，去程沿 $q=q_E$，回程沿 $p=p_E$。因此 $\tau_-$ 是两时刻中较早的一个，$\tau_+$ 是较晚的一个。

由加速坐标的定义，$-p_E=\rho_E e^{-\theta_E}$、$q_E=\rho_E e^{\theta_E}$。于是
$$
\begin{aligned}
\frac{\tau_-+\tau_+}{2}
 &=\frac{R}{2c}\ln\frac{q_E}{-p_E}
 =\frac{R}{c}\theta_E,\\
\frac{c(\tau_+-\tau_-)}{2}
 &=\frac{R}{2}\left|\ln\frac{(-p_E)q_E}{R^2}\right|
 =R\left|\ln\frac{\rho_E}{R}\right|.
\end{aligned}
$$
绝对值反映了两种可能的往返次序；若 $\rho_E=R$，则 $E$ 在观察者自身的世界线上，往返退化为零程，正是题设排除的情形。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** $\gamma_b=5/4$。代入式（6.1），$T'=(5/4)(7-3/5)=8$，$x'=(5/4)(1-21/5)=-4$，$y'=4$。原平方间隔为 $49-1-16=32$，新平方间隔为 $64-16-16=32$。二者时间分量均为正，是同一未来类时位移的两种坐标。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 两个因果条件分别给
$$
\sqrt{X^2+Y^2}\le T,\qquad
\sqrt{(2-X)^2+Y^2}\le 6-T.
$$
欧氏三角不等式应用于 $(X,Y)$ 与 $(2-X,Y)$，两距离之和至少为 $|(2,2Y)|=2\sqrt{1+Y^2}$，而前面两式相加给它至多为 $6$。因此 $|Y|\le\sqrt8$。当 $X=1,T=3,Y=\pm\sqrt8$ 时，两距离都等于 $3$，可取等号。反过来若 $|Y|=\sqrt8$，两向量须在同一正射线上；因为它们相同的第二分量 $Y$ 非零，必须是相同向量，故 $X=1$，两距离各为 $3$ 又迫使 $T=3$。所以恰这两个事件取到最大值。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 写两向量为 $T(1,\mathbf n)$、$S(1,\mathbf m)$，其中 $T,S>0$ 且 $\mathbf n,\mathbf m$ 都是单位向量。相加后时间分量正，而平方间隔为
$$
(T+S)^2-|T\mathbf n+S\mathbf m|^2=2TS(1-\mathbf n\cdot\mathbf m).
$$
点积等于一恰在 $\mathbf n=\mathbf m$ 时成立，故同射线的和仍类光，其他情形为类时。一条真正拐弯的两段未来光路的端点差等于两个不同射线上的非零位移之和，因而类时；光直达的端点差则为类光，两者不能相等。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** $Le_0=(5/4,3/4,0)$，可选 $\boldsymbol\beta=(3/5,0)$。直接计算 $B_{\boldsymbol\beta}L(T,x,y)=(T,-y,x)$，因为前两行的二维块作了相反的 boost，最后一行不变。故 $R(x,y)=(-y,x)$，是空间中转过 $\pi/2$ 的正交变换，行列式为 $1$。于是 $L=B_{-\boldsymbol\beta}\operatorname{diag}(1,R)$，两个因子都保未来，且行列式均为 $1$。这也直接验证初给的 $L$ 是 Lorentz 变换，无需先假设它有这个性质。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 位移的轴向分量是 $(3/5)\,3+(4/5)\,4=5$，所以 $T'=\gamma_b(2-5b)$。依次代入给 $2,0,-5/4$；最后一步的 $\gamma_{3/5}$ 等于 $5/4$。因此三系分别读作先后、同时、相反先后。原间隔为 $4-9-16=-21$，是类空位移；没有未来因果曲线能连接两事件，故这种翻转没有改变因果偏序。若问题用秒作时间单位，以上坐标读数均再除以 $c$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 初始 $\mu=4/5$，垂直分量大小为 $3/5$，故 $1-b\mu=1-(3/5)(4/5)=13/25$，$D=(5/4)(13/25)=13/20$。新方向的轴向分量 $(4/5-3/5)/(13/25)=5/13$，垂直分量 $(3/5)/(13/20)=12/13$。平方和为 $(25+144)/169=1$，与 $K'$ 的类光性质一致。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 令 $\omega'_+$、$\omega'_-$ 是新系的正、负向读数。由例题 7.4，
$$
R=\frac{\omega'_-}{\omega'_+}=\frac{1+b}{1-b}=e^{2\eta}.
$$
因此 $b=(R-1)/(R+1)$，$\eta=\tfrac12\log R$。仅有比值不能恢复频率的绝对尺度：两束原频率同时乘以同一正数，$R$ 不变。若还知任意一束的绝对读数，可按 $\omega=\omega'_+\sqrt R$ 或 $\omega=\omega'_-/\sqrt R$ 求出原角频率；两束读数都知时，就是 $\omega=\sqrt{\omega'_+\omega'_-}$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 此时 $\gamma_b=5/3$。若旧系横向，$\mu=0$，故 $\omega'/\omega=5/3$，$\mu'=-4/5$。若指定新系横向，式（7.3）的分母为正，$\mu'=0$ 等价于 $\mu=b=4/5$，于是 $\omega'/\omega=(5/3)(1-16/25)=3/5$。两种倍率不同，因为旧系中所选的轴向分量首先就不同。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 两束初始轴向分量都是零，故各自频率乘 $5/4$，新方向变为 $(-3/5,4/5)$ 与 $(-3/5,-4/5)$。点积为 $9/25-16/25=-7/25$。原来反向，$1-\cos\vartheta=2$；现在
$$
\frac{\omega'_1\omega'_2}{\omega_1\omega_2}(1-\cos\vartheta')
=\frac{25}{16}\left(1+\frac7{25}\right)=2 .
$$
因而按式（7.4）对账一致。两束光在旧系相反，但不会在每个惯性系都相反。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 记 $\gamma_j=(1-b_j^2)^{-1/2}$。第一次之后轴向分量 $\mu_1=(\mu-b_1)/(1-b_1\mu)$。故总倍率为
$$
\begin{aligned}
D_1 D_2
&=\gamma_1\gamma_2(1-b_1\mu)(1-b_2\mu_1)\\
&=\gamma_1\gamma_2\bigl(1+b_1b_2-(b_1+b_2)\mu\bigr).
\end{aligned}
$$
按第四章，合成速度 $b_*=(b_1+b_2)/(1+b_1b_2)$，而 $\gamma_*=\gamma_1\gamma_2(1+b_1b_2)$（把 $b_*$ 代进 $1-b_*^2$，且 $1+b_1b_2>0$）。这使总倍率等于 $\gamma_*(1-b_*\mu)$。取 $b_2=-b_1$ 得 $b_*=0$，倍率为 $1$；由式（6.1）两矩阵互逆，整个光波向量复原，所以不只频率，全部传播方向也回到原值。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** $\gamma=1/\sqrt{1-(3/5)^2}=5/4$，故 $E=5mc^2/4$、$p_\parallel=3mc/4$，动能为 $mc^2/4$。有 $E^2-c^2p_\parallel^2=(25/16-9/16)m^2c^4=m^2c^4$。用 $b=3/5,\ \gamma_b=5/4$ 代入（8.3），得 $p_\parallel'=0,\ E'=mc^2$，这是粒子的静止系。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 由质量壳和题给方向，$p_\parallel=-4mc/3$，故旧系速度为 $-4c/5$。取 $b=3/5$ 后，
$$
\frac{E'}{mc^2}=\frac54\left(\frac53+\frac45\right)=\frac{37}{12},\qquad
\frac{p_\parallel'}{mc}=\frac54\left(-\frac43-1\right)=-\frac{35}{12}.
$$
所以新速度为 $-35c/37$。质量壳仍由 $37^2-35^2=12^2$ 核对；新系向正向走，使它读出的负向速度模增大但仍小于 $c$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 原轴向动量为零，第二轴动量为 $E/c$。新系 $\gamma_b=5/4$，由（8.3）得 $E'=5E/4$、$\mathbf p'=(-3E/(4c),E/c)$。其模为 $5E/(4c)=E'/c$，核对了无质量壳。除以动量模得方向 $(-3/5,4/5)$，与（7.3）从光波相位算出的方向一致。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 从 $dp/dt=f$ 和静止初值得 $p(t)=ft$。由（8.2）的正根及速度公式，
$$
E(t)=\sqrt{m^2c^4+c^2f^2t^2},\qquad
v(t)=\frac{c^2ft}{\sqrt{m^2c^4+c^2f^2t^2}}.
$$
直接对根式求导，$dE/dt=fv(t)$，所以三力从零时刻做的功为
$$
\int_0^t f v(s)\,ds=E(t)-mc^2.
$$
在任一有限时刻速度都小于 $c$；动量则随 $t$ 线性增大。这里的“恒定”指给定坐标系的 $dp/dt$，不是说沿固有时的四力向量各分量恒定。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 由 $g(P,W)=mc(\cosh\eta\cosh\zeta-\sinh\eta\sinh\zeta)=mc\cosh(\eta-\zeta)$，得 $E_W=mc^2\cosh(\eta-\zeta)$。取观察者静止系的正向单位轴 $S_W=(\sinh\zeta,\cosh\zeta)$，有 $g(S_W,W)=0,\ g(S_W,S_W)=-1$，故有符号空间动量为 $-g(P,S_W)=mc\sinh(\eta-\zeta)$。$\cosh$ 在零处唯一取最小 $1$，因此恰当 $\eta=\zeta$ 时能量最小，且动量为零。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 三种情形总能量皆为 $2e$。同向时总动量模为 $2e/c$，所以 $M=0$，没有质心系。反向时总动量为零，故 $M=2e/c^2$，旧系已是质心系。正交时总动量模为 $\sqrt2\,e/c$，故 $M=\sqrt2\,e/c^2$，有质心系，且其速度大小是 $c^2(\sqrt2\,e/c)/(2e)=c/\sqrt2$，方向沿两个光子动量的和。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 动粒子 $\gamma=5/4$，和静止粒子相加得 $E=9mc^2/4,\ p_\parallel=3mc/4$，故
$$
M=\frac{\sqrt{81-9}}4\,m=\frac{3\sqrt2}{2}\,m,\qquad v_*=\frac c3 .
$$
质心系中两粒子动量反向等模，质量又相同，由质量壳它们能量相等，因此每个能量为 $Mc^2/2=3\sqrt2\,mc^2/4$。也可用（8.3）计算原先静止的粒子：$b=1/3$ 给 $\gamma_b=3/(2\sqrt2)$，所以 $E'=3\sqrt2\,mc^2/4$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** $4m>m+2m$，所以定理 9.3 的构造可用。代入（9.3）得到
$$
E_{1*}=\frac{13}{8}mc^2,\qquad E_{2*}=\frac{19}{8}mc^2,\qquad
p_*=\frac{\sqrt{105}}8mc.
$$
因为 $(16-9)(16-1)=105$，且 $13^2-105=8^2,\ 19^2-105=16^2$，两个质量壳都可核对。质心系中总四动量固定为 $(Mc,\mathbf0)$，故这些数只由 $M,m_1,m_2$ 决定；若要求实验系中的分量，才需要给出两系相对运动及出射方向。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 静止一方时用（9.5）得 $K_{A,\min}=(9-4)mc^2/2=5mc^2/2$。移动一方的总能量为 $7mc^2/2$，动量由质量壳给出 $3\sqrt5\,mc/2$。两者总能量为 $9mc^2/2$，故质心速度大小为 $(\sqrt5/3)c$，方向与移动一方相同。若两方相向且等能，使旧系已经是质心系，最少需要总能量 $3mc^2$，各份总能量 $3mc^2/2$，故各自动能只需 $mc^2/2$。这两个门槛分属不同的总动量条件。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 若 $M=m$，质心总能量是 $mc^2$，单有质量粒子的能量就至少是 $mc^2$，没有给非零光子留下正能量，故不可行。若 $M=2m$，由（9.3）得
$$
E_{\gamma*}=\frac{3}{4}mc^2,\qquad p_*=\frac{3}{4}mc,\qquad
E_{m*}=\frac54 mc^2.
$$
两能量相加确为 $2mc^2$，且有质量粒子满足 $(5/4)^2-(3/4)^2=1$，光子满足 $E_{\gamma*}=cp_*$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** $\beta\cdot u=0$，$\gamma_\beta=5/4$，所以 $u'=(-3/5,16/25)$。其模平方为 $9/25+256/625=481/625$，一减之为 $144/625$；右边同为 $(9/25)/(25/16)=144/625$。纵向位置坐标不变，而该对象的时间增量在此例中增大为原来的 $5/4$，所以纵向速度乘 $4/5$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** $\beta=0$ 时明显成立。否则用同一个沿 $\beta$ 的基底。正交分量经两次都不动；若 $\beta=se$ 且 $|e|=1$，两次时间与平行坐标运算为 $(T,x_\parallel)\mapsto\gamma_s(T-sx_\parallel,x_\parallel-sT)$ 再套相同公式但速度改为 $-s$。相加后两个交叉项各自抵消，两分量均乘 $\gamma_s^2(1-s^2)=1$。两次不同方向的换系不共享这组平行分量，不能做这种抵消；(10.5) 给出两个非零垂直速度的反例。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 两次倍率都是 $\gamma=5/4$。先横后纵得 $w=(3/5,12/25)$；交换顺序得 $w'=(12/25,3/5)$。前一种的 $\tan\theta=\gamma(3/5)^2/2=9/40$，正余弦为 $9/41,40/41$。交换后整个矩阵是前一个的转置，因为两个因子各自对称。空间块的迹不变，$D_{21}-D_{12}$ 反号，故后者转角为 $-\theta$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 解 $L(a,x,y)^{\mathsf T}=e_0$，第三行给 $x=0$，第二行给 $y=3a/5$，代入第一行得到 $a=5/4,y=3/4$。故 $w=(0,3/5)$。对应 $B(w)$ 的第一行和 $L$ 相同，空间两行分别是 $(0,1,0)$ 与 $(-3/4,0,5/4)$。在作用过 $B(w)$ 后，把空间坐标作 $(X,Y)\mapsto(-Y,X)$，所得正是 $L$。这先确定时间轴，再对齐空间轴；不能把非正交的空间块 $D$ 本身当成旋转矩阵。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** $B(v)$ 的第一行是 $(\gamma_v,-\gamma_v v^{\mathsf T})$，$B(u)$ 的第一列是 $(\gamma_u,-\gamma_u u)^{\mathsf T}$，故乘积的左上量是 $\gamma_v\gamma_u(1+v\cdot u)$。式 (10.4) 中旋转不改变时间分量，该量又等于 $\gamma_w$。取任意 $u\ne0$ 且 $|u|<1$、$v=-u$，上述值为 $\gamma_u^2(1-|u|^2)=1$，从而 $w=0$；练习 10.2 证明乘积是 $I$，这里剩下的旋转恰为恒等。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $c/R=2$、$\beta=1/2$，所以 $t_+=2\pi,t_-=2\pi/3$。固有时差为 $(\sqrt3/2)(4\pi/3)=2\pi\sqrt3/3$。同步缺口是实验室时差的一半，即 $2\pi/3$；转成固有时再乘 $\sqrt3/2$，不是把同一个时间单位下的两个量直接混用。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 替换 $\Omega\mapsto-\Omega$ 交换 $t_+,t_-$，固有时倍率 $\sqrt{1-\beta^2}$ 不变，因此 $\Delta\tau$ 反号。式 (11.3) 的分母不变、分子反号，所以正向环路的同步缺口也反号。若 $\Omega=0$，两到达共同为 $2\pi R/c$，两种差都为零。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 因转动为正，正向信号较晚；两时长之比为 $(1+\beta)/(1-\beta)=3$，解得 $\beta=1/2$。分别化简
$$
\tau_+=\frac{2\pi R}{c}\sqrt{\frac{1+\beta}{1-\beta}},\qquad
\tau_-=\frac{2\pi R}{c}\sqrt{\frac{1-\beta}{1+\beta}},
$$
故 $\tau_+$ 趋向无穷，$\tau_-$ 趋向零。$\beta=1$ 本身不是类时观察者，不能真的代入另作例子。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 局部同时条件让 $dt-k\,d\theta=0$，所以 (11.4) 给长度元 $R\gamma|d\theta|$；沿正向积分得 $L_{\mathrm{loc}}=2\pi R\gamma$。代入 $2L_{\mathrm{loc}}v/c^2=4\pi R^2\Omega\gamma/c^2$，等于 (11.1)。实验室同一时刻用的是 $dt=0$，长度元是 $R|d\theta|$，得到 $2\pi R$；局部同时的圆周连线还存在 (11.3) 的时间缺口，不能把两种相加的「同时」当成同一件事。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 局部有符号速度为 $R\gamma^2u_\pm/(1-ku_\pm)$。因为 $Ru_+=c-v,\,Ru_-=-(c+v)$、$k=Rv/(c^2-v^2)$，分别算得 $1-ku_+=c/(c+v)$、$1-ku_-=c/(c-v)$，均为正。于是正向速度是 $\gamma^2(c-v)(c+v)/c=c$，负向速度是其相反数。这里使用的是局部时间增量，不是整段环行的实验室时间。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $dt=dt'/\kappa$，所以 $N'=N/\kappa$，而 $\partial_{t'}=\partial_t/\kappa$，故 $\mathcal E'=g(k,\partial_{t'})=\mathcal E/\kappa$。钟读数满足 $N'dt'=Ndt$，频率读数 $\mathcal E'/N'=\mathcal E/N$，因此两频率及其比均不变。固定位置的加速度也不变，因为 $\nabla_h\log N'=\nabla_h\log N$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 内、外两只钟的加速度计读数分别是 $c^2/R$ 与 $c^2/(2R)$。内向外发光时，接收频率除以发射频率为 $R/(2R)=1/2$。径向零间隔给 $dt=(R/c)(d\rho/\rho)$，所以飞行的坐标时差为 $(R/c)\log2$。这也是 $\rho=R$ 的钟在这同一个坐标时间区间里走过的时间；在外端同一个坐标区间，钟走过其两倍。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** （12.3）给固定位置的加速度向正 $z$，大小为
$$
c^2\frac{d}{dz}\log(1+az/c^2)=\frac{a}{1+az/c^2}.
$$
令 $R=c^2/a$、$\rho=z+R$。则 $N=\rho/R$、$dz=d\rho$，且区域 $z>-R$ 恰好化为 $\rho>0$，所以度量与例题 12.2 逐项相同。$z=0$ 是参考钟所在的位置，读数为 $a$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 固定位置时 $dx^i=0$，故钟的四速度仍是 $\partial_t/N$。度量系数仍与 $t$ 无关，沿仿射测地线 $g(k,\partial_t)$ 仍守恒，因此同一条光线的频率比仍为 $N(x_{\mathrm e})/N(x_{\mathrm r})$。但与钟的四速度正交的位移现在须满足
$$
c^2 N^2dt+\sum_i\beta_i\,dx^i=0.
$$
旋转圆周的（11.2）有 $c^2N^2=c^2-v^2$、角向 $\beta_\theta=-R^2\Omega$，故这正是上一章绕圈同步时求到的方程，而非 $dt=0$。时间平移的守恒与坐标时切片是否局部同时是两个条件。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 置 $p_{\mathrm e}=\Phi(x_{\mathrm e})/c^2$、$p_{\mathrm r}=\Phi(x_{\mathrm r})/c^2$。精确比值是
$$
\frac{1+p_{\mathrm e}}{1+p_{\mathrm r}}
=1+(p_{\mathrm e}-p_{\mathrm r})-\frac{p_{\mathrm r}(p_{\mathrm e}-p_{\mathrm r})}{1+p_{\mathrm r}}.
$$
因此余项绝对值至多 $2\varepsilon^2/(1-\varepsilon)$。固定位置的加速度空间向量为 $\nabla_h\Phi/(1+\Phi/c^2)$。这个向量是让观察者保持固定位置所需的固有加速度，不是把同一物体释放后的自由落体四加速度。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 向外光保持 $t-r_*/c$ 不变，所以
$$
\Delta t=\frac{r_*(3r_s)-r_*(2r_s)}{c}
=\frac{r_s}{c}(1+\log2).
$$
若内端改为 $r_{\mathrm e}>r_s$，该时差为
$$
\frac{3r_s-r_{\mathrm e}}{c}
+\frac{r_s}{c}\log\!\frac{2r_s}{r_{\mathrm e}-r_s}.
$$
当 $r_{\mathrm e}\downarrow r_s$ 时，先前发射点对应的固定外部标尺产生对数发散。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 对 $e=1$，积分 $d\tau=-\sqrt{r/r_s}\,dr/c$ 得 $(2/(3c\sqrt{r_s}))[(4r_s)^{3/2}-r_s^{3/2}]=14r_s/(3c)$。对一般 $e>0$，靠近 $r_s$ 且向内时 $\dot r=-c\sqrt{e^2-F}$，故
$$
\dot v=\frac{e-\sqrt{e^2-F}}{F}
=\frac{1}{e+\sqrt{e^2-F}}\longrightarrow \frac1{2e}.
$$
有理化表明分子和分母在外部坐标中同时趋零时，新的坐标速度仍有限。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** $F(2r_s)=1/2$、$F(4r_s)=3/4$，向外频率比为 $\sqrt{2/3}$。由于 $h^{rr}=F$，所以
$$
a_{\rm stat}=c^2\sqrt F\,\partial_r\log\sqrt F
=\frac{c^2r_s}{2r^2\sqrt F}.
$$
在 $2r_s$ 与 $4r_s$ 处的大小之比为 $(4r_s/(2r_s))^2\sqrt{(3/4)/(1/2)}=4\sqrt{3/2}$。两个比值检验不同量：前者只取决于端点 lapse，后者还含它的空间变化率。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 记所给切向量为 $Y$。若 $dv(Y)=0$，由命题 13.1 的证明，$Y$ 是 $-\partial_r$ 的正倍数，故 $dr(Y)<0$。若 $dv(Y)>0$，在 $F=0$ 的点，因果条件是 $-2c\,dv(Y)\,dr(Y)-r_s^2|d\Omega(Y)|^2\ge0$，其中 $|d\Omega(Y)|$ 为单位球面度量下的角速度大小。因此 $dr(Y)\le0$。当 $dr(Y)=0$，角速度也必须为零，且 $g(Y,Y)=0$，所以这个方向为沿地平线的零方向，不可能类时。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 置 $\delta=r-r_s$，则 $F=\delta/(r_s+\delta)$。径向长度为
$$
\rho(r)=\int_0^\delta \sqrt{\frac{r_s+s}{s}}\,ds
=2\sqrt{r_s\delta}\,[1+O(\delta/r_s)].
$$
这里把 $\sqrt{1+s/r_s}$ 估计为 $1+O(\delta/r_s)$ 后再积分。另一方面 $N=\sqrt{\delta/r_s}[1+O(\delta/r_s)]$，故 $N/\rho\to 1/(2r_s)$。前题的加速度式给
$$
\rho\,a_{\rm stat}=\frac{\rho}{N}\frac{c^2r_s}{2r^2}\longrightarrow c^2.
$$
这反映的是保持不下落所需的加速度，和（13.3）中下落的测地线保持零固有加速度并不冲突。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 此时 $V_0=0$，故 $\dot r=\pm e$，半径是仿射参数的线性函数。与 $\dot t=e/F$ 相除得 $dr/dt=\pm F$，即第十三章在 $c=1$ 时的结果。两种速度使用了不同参数。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 在 $r=3M$，$F=1/3$ 且 $|\ell|/e=3\sqrt3M$，所以 $|d\varphi/dt|=F|\ell|/(er^2)=1/(3\sqrt3M)$。一周用时 $6\pi\sqrt3M$，这里时间仍以长度计。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 转折时 $b=r/\sqrt F$，故 $r=6M$ 给 $b=3\sqrt6M$。外侧势严格下降，$6M$ 正是外根。两根之间 $V_0>e^2$，会要求 $\dot r^2<0$，从远处来的入射支不能跨过这个禁区到达内根。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 左边乘 $r^3$ 得 $r^3-27M^2r+54M^3$，等于题给的乘积。在 $r>3M$ 的入射支上，
$$
\frac1{|\dot r|}=\frac1{e(r-3M)}\sqrt{\frac{r^3}{r+6M}}.
$$
根号因子趋于严格正数，故积分与 $\int dr/(r-3M)$ 同型，在 $3M$ 处发散。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** $\dot v=(e+\dot r)/F$ 且 $e^2-\dot r^2=F\ell^2/r^2$。入射时 $e-\dot r>0$，所以 $\dot v=\ell^2/[r^2(e-\dot r)]\to\ell^2/(8eM^2)$，其中用了 $\dot r\to-e$。若 $\ell=0$，则 $\dot v=0$，即入射零线的 $v$ 恒定。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 圆轨公式给 $|\ell|=\sqrt{12}M=2\sqrt3M$，$e^2=16/18=8/9$，未来方向取 $e=2\sqrt2/3$。此时 $V''=0$，径向线性化频率为零；势本身并非在邻域内恒定，只是没有正的二次势阱。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 将 $\ell^2(r_0-3M)=Mr_0^2$ 视为半径的二次方程，得
$$
r_\pm=\frac{\ell^2\pm\sqrt{\ell^4-12M^2\ell^2}}{2M}.
$$
求导可知 $Mr^2/(r-3M)$ 在 $(3M,6M)$ 从无穷降至 $12M^2$，在 $(6M,\infty)$ 又升到无穷。故内根不稳定、外根稳定；等号时两根合在临界半径 $6M$，更小时无外部类时圆轨。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 根号 $\sqrt{1-6/8}=1/2$，所以一个径向周期的方位增量趋于 $4\pi$，扣去一圈后的进动趋于 $2\pi$。若只按模一圈记录近心点方向，这个极限恰好和原方向一样；但粒子在这期间转了两圈，方位频率是径向频率的两倍。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 圆轨公式减一得 $e^2-1=M(4M-r)/[r(r-3M)]$。分母为正，故 $r>4M$ 时 $e^2<1$。这个能量不能从任意远处来、也不能进入任意大的半径，因为远处的势趋于 $1$；$4M$ 到了远处的能量边界。$6M$ 则由固定 $\ell$ 的二阶导变号决定。特别在 $4M<r<6M$，能量低于远处门槛，圆轨却仍不稳定。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 把积分中 $\dot\varphi=\ell/r^2$ 换成 $\dot t=e/F(r)$，即新分子为 $e/F(r(\zeta))$。代入 $\zeta=\sqrt\epsilon\sin\theta$ 后，被积函数一致趋于 $e_0/[F(r_0)\omega_r]$，其中 $e_0=\sqrt{V(r_0)}$。因此往返坐标时间趋于 $2\pi e_0/[F(r_0)\omega_r]=2\pi/\Omega_r$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 按 $b=r_0/\sqrt{1-2M/r_0}$，在 $r_0=4M$ 时 $b=4\sqrt2\,M$，在 $r_0=6M$ 时 $b=3\sqrt6\,M$。两者的平方分别为 $32M^2,54M^2$，都大于 $b_c^2=27M^2$，故允许从远处入射并由外根转回。前者有更小的 $b$、更大的 $h$，由命题 16.1，它的 $\Phi$ 和偏折角 $\alpha=\Phi-\pi$ 均较大。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $W(0)=1,\ W(1)=3/2$，并且 $W'(z)=1-(1+z)^{-2}>0$ 对 $0<z<1$ 成立。对固定 $h\in(0,2/3)$，函数 $(1-hW)^{-1/2}$ 随 $W$ 严格增大，所以在内部积分点严格介于 $(1-h)^{-1/2}$ 与 $(1-3h/2)^{-1/2}$ 之间。乘正的 $2/\sqrt{1-z^2}$ 后积分，该权重的积分为 $\pi$，从而题两界均成立且是严格的。只有 $h=0$ 的平直极限使两端一起取等。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 记有限端点之间的方位增量为 $\Phi_{\mathrm{fin}}$。少量的是两段尾积分；对 $R$ 足够大，$0\le b^2 F(r)/r^2\le b^2/R^2\le1/2$。由 $(1-u)^{-1/2}=1+O(u)$ 在此区间有统一常数，
$$
\int_R^\infty\frac{b\,dr}{r^2\sqrt{1-b^2F(r)/r^2}}
=\int_R^\infty \left(\frac b{r^2}+O(b^3/r^4)\right)dr
=\frac bR+O(b^3/R^3).
$$
因此 $\Phi-\Phi_{\mathrm{fin}}=b(R_1^{-1}+R_2^{-1})+O(b^3(R_1^{-3}+R_2^{-3}))$。这比较的是坐标方位积分，不声明它是有限半径观察者量到的局部夹角。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 把 $1/\sqrt{1-2M/r_0}$ 作二阶展开并乘 $r_0$，得
$$
b=r_0+M+\frac{3M^2}{2r_0}+O(M^3/r_0^2).
$$
在弱场下 $r_0\sim b$，该式先给 $r_0=b-M+O(M^2/b)$，故在二阶项的分母里把 $r_0$ 改成 $b$ 只增添 $O(M^3/b^2)$。所以 $r_0=b-M-\frac{3M^2}{2b}+O(M^3/b^2)$。只重写 $4M/r_0$ 会得到 $4M/b+4(M/b)^2+O((M/b)^3)$；还必须加上原先以 $r_0$ 计的 $(15\pi/4-4)(M/r_0)^2$，完整二阶系数才变成 $15\pi/4$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 在 $0\le h\le1/3$，$1-hW\ge1/2$ 且 $W\le3/2$，所以对 $h$ 的一阶、二阶导数都由常数乘 $(1-z^2)^{-1/2}$ 统一控制。积分式还能延拓到零的一小段两侧，故可移动导数。由
$$
\frac{\partial}{\partial h}(1-hW)^{-1/2}
=\frac W2(1-hW)^{-3/2},\qquad
\frac{\partial^2}{\partial h^2}(1-hW)^{-1/2}
=\frac{3W^2}{4}(1-hW)^{-5/2}
$$
和积分外的因子二，$\alpha'(0)=I_1=2$，$\alpha''(0)=\tfrac32 I_2=15\pi/8-2$。二阶 Taylor 系数是此二阶导数再除以二，与定理一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 先直接平方得到 $(b_c/b)^2=(1-\delta/2)^2(1+\delta)=1-3\delta^2/4+\delta^3/4$。写 $q=3\delta^2/4-\delta^3/4$，则 $b/b_c=(1-q)^{-1/2}$。有理化给
$$
\epsilon=\frac{q}{\sqrt{1-q}\,[1+\sqrt{1-q}]} .
$$
分母等于 $2+O(q)$，所以 $\epsilon=q/2+O(q^2)=3\delta^2/8+O(\delta^3)$。线性项的消失已在第一条精确代数等式里可见，无需借助对数展开。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 令 $s=\delta\sinh^2 v$，有 $ds=2\delta\sinh v\cosh v\,dv$，而分母为 $\delta\sinh v\cosh v$；取 $v>0$ 后相消，边界按积分极限处理。故积分为
$$
2\operatorname{arsinh}\sqrt{a/\delta}
=2\log\!\left(\frac{\sqrt a+\sqrt{a+\delta}}{\sqrt\delta}\right)
=\log(4a/\delta)+o(1).
$$
最后一步用固定 $a>0$ 时分子趋于 $2\sqrt a$。$a$ 改变常数项 $\log(4a)$，不改变 $-\log\delta$ 的系数。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 令 $v=\sqrt{1-2s/3}$，则 $(1/v-1)\,ds/s=-2\,dv/(1+v)$；积分从 $v=1$ 到 $\sqrt{1-2a/3}$，所以
$$
J(a)=2\log\frac{2}{1+\sqrt{1-2a/3}} .
$$
其在 $a\downarrow0$ 时趋于零，符合小区间的可积性。将命题 17.1 的拆分限制到 $[0,a]$，同一个常数上界仍控制减项后的被积函数，故余项趋于 $J(a)$。模型积分由上一题给 $\log(4a/\delta)+o(1)$，两项相加即是 $\Phi_a/2$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 因 $\Phi=\alpha+\pi$，公式 (17.3) 给
$$
\frac{\Phi}{2\pi}
=\frac{\log(1/\epsilon)}{2\pi}
+\frac{\log(216(7-4\sqrt3))}{2\pi}+o(1).
$$
向下取整只减去在 $[0,1)$ 内的数，故 $N(\epsilon)=\log(1/\epsilon)/(2\pi)+O(1)$。在两个未取整的公式相减，常数抵消，得到把 $\epsilon$ 换成 $\lambda\epsilon$ 的圈数差趋于 $-\log\lambda/(2\pi)$。但例如 $\lambda=e^{-\pi}$，这个差趋于 $1/2$。用 $\Phi$ 的连续严格单调性，选一列使原未取整读数为 $n+1/4$，另一列使它为 $n+3/4$，两列的 $\epsilon$ 都趋零。加上接近半圈后，取整差在第一列最终为零，第二列最终为一；所以一般没有取整后的极限。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 在 $b=b_c$ 的外部入射支上，记 $\rho=r-3M>0$。使用
$1-b_c^2F/r^2=(r-3M)^2(r+6M)/r^3$，并取 $dr/d\varphi$ 的负号，得
$$
\frac{d\rho}{d\varphi}=
-\frac{r^2}{b_c}\sqrt{1-b_c^2F/r^2}
=-\kappa(r)\rho,\qquad \kappa(r)=\frac{\sqrt{r(r+6M)}}{b_c}.
$$
由已知临界渐近行为，$r\to3M$；其间 $\dot\varphi=\ell/r^2$ 最终有正下界，所以 $\varphi\to+\infty$。$\kappa(3M)=1$，光滑性给 $|\kappa(r)-1|\le C\rho$，且靠近时 $\kappa(r)\ge1/2$。微分不等式先给 $\rho(\varphi)\le C_1 e^{-\varphi/2}$，于是 $1-\kappa(r(\varphi))$ 对 $\varphi$ 绝对可积。再用 $(\log\rho+\varphi)'=1-\kappa(r(\varphi))$，知 $\log\rho+\varphi$ 有有限实数极限。取指数就得 $\rho e^\varphi$ 趋向严格正的有限常数；该常数与方位角零点的选择有关。

</div>
