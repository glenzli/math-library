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


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 平直意味着 $\mathcal R=0$，所以 $A''=0$。初值给 $A(\lambda)=\lambda I$，在 $\lambda>0$ 时 $D=\lambda$、$\theta=2/\lambda$。虽然初顶点的两个坐标位移都为零，随后两列立即线性张开，且 $\det A=\lambda^2$ 在正仿射时间不再为零。膨胀始终为正，也不是定理 18.3 要求的初始收拢。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $\det A=(1-a\lambda)(1-b\lambda)$，较早的正零点是 $1/a$。在零处 $B=\operatorname{diag}(-a,-b)$，故 $\theta(0)=-(a+b)$，定理给上界 $2/(a+b)$，因 $a>b$，它严格大于 $1/a$。初剪切是 $\operatorname{diag}((b-a)/2,(a-b)/2)$，范数平方为 $(a-b)^2/2>0$。所以即使 Ricci 为零，半径尺度也已经满足 $D''(0)<0$，它落在初切线下方并比初切线更早到达零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** $A(0)=I$、$B(0)=-aI+bJ$，于是 $\theta(0)=-2a<0$，但
$$
\det A=(1-a\lambda)^2+b^2\lambda^2>0 .
$$
它对实 $\lambda$ 始终正，因为两项不能同时为零。初 Wronskian 为 $A'(0)-A'(0)^{\mathsf T}=2bJ\ne0$，随后保持这一值。该束不是无旋束；不能像式（18.2）那样将 $B$ 的迹平方分解为纯膨胀加非负剪切。因此这个例子没有违反聚焦定理的前提。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 共同顶点初值与矩阵方程的唯一性给 $A=fI$，$f''+Kf=0$、$f(0)=0,f'(0)=1$。若 $K>0$，$f=\sin(\sqrt K\,\lambda)/\sqrt K$，$D=|f|$，第一个正零点在 $\pi/\sqrt K$。若 $K=0$，$f=\lambda$，正时间没有第二个零点。若 $K<0$，$f=\sinh(\sqrt{-K}\,\lambda)/\sqrt{-K}$，在正时间严格正，也无首焦点。三种情形都从同样的速度尺度离开顶点，区别只在横向曲率。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 保持同一 $A$ 函数沿光线的读数，有 $d/d\widetilde\lambda=c^{-1}d/d\lambda$。因此 $\widetilde B=B/c$、$\widetilde\theta=\theta/c$。新的切向为 $\widetilde k=k/c$，曲率算子含两次 $k$，故 $\widetilde{\mathcal R}=\mathcal R/c^2$。界给的剩余新参数长度是 $2/|\widetilde\theta_0|=2c/|\theta_0|$，恰是旧参数长度乘 $c$，所以描述的是同一个沿光线的位置。$\det A$ 的零点也只换了其坐标名称。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 规模因子恒定，故 $1+z=1$ 且 $\chi=(t_o-t_s)/a_0$。平坦情形的 $S_0(\chi)=\chi$，故 $D_A=D_L=t_o-t_s$。正曲率情形 $S_1(\chi)=\sin\chi$，所以 $D_A=D_L=a_0\sin((t_o-t_s)/a_0)$，此式在所给路线范围内适用。$\chi=\pi$ 是共动球面的反点，所有发出的径向方向再次收束到同一点，给零截面；穿过它之后不能继续将这份有单条主像的径向面积计算直接当作单条无焦路线。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 这里 $a_o=1$、$H(t)=2/(3t)$，并由 $1+z=(t_o/t_s)^{2/3}$ 得 $H(z)=H_o(1+z)^{3/2}$。积分得到
$$
D_A(z)=\frac{2}{H_o(1+z)}\big(1-(1+z)^{-1/2}\big).
$$
令 $x=\sqrt{1+z}>1$，括号连同分母合为 $x^{-2}-x^{-3}$。它对 $x$ 的导数为 $(3-2x)/x^4$，故最大在 $x=3/2$，也就是 $z=5/4$。小物体在同一视线横截方向上的视角线尺度正比于物体尺寸除以 $D_A$，故固定尺寸的物体在那里看起来最小，而不是最大。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 红移为 $1+z=t_o/t_s$，而 $\chi=\int_{t_s}^{t_o}dt/t=\log(1+z)$。所以
$$
D_A=t_s\sinh(\log(1+z))
=\frac{t_o}{2}\left(1-(1+z)^{-2}\right).
$$
由于 $\ddot a=0$ 且 $\dot a^2+K=1-1=0$，（19.3）的右侧为零；无剪切时即读到 $\operatorname{Ric}(k,k)=0$。红移来自比较不同共动观测者对同一光线的频率，取决于在发射和接收两端的尺度比。曲率聚焦则是沿光线的横向 Jacobi 效应；一个不为零，不会迫使另一个也不为零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** $a_o=1$，故 $\chi(z)=z/H$，
$$
D_A=\frac{z}{H(1+z)},\qquad D_L=\frac{z(1+z)}{H}.
$$
当 $z\to\infty$，$D_A$ 趋于 $1/H$，而 $D_L$ 按 $z^2/H$ 增长。这里 $\ddot a/a=H^2$、$\dot a^2/a^2=H^2$ 且 $K=0$，代入（19.3）得 $D_A''=0$，撇是仿射导数。这与 $D_A$ 作为红移的函数有渐近上界并不矛盾：红移不是仿射参数，且从观测点往过去的这个图内，仿射参数可以只走有限范围。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 计算 $D_A=aS_K(\chi)$ 的仿射导数，得（19.3）的第一式 $D_A'=\omega(S_K'-\dot a\,S_K)$。在观测点 $\chi=0$，$S_K(0)=0,S_K'(0)=1$，故 $D_A'=\omega_o$。整条路线换一个正仿射尺度，会给 $\omega_s,\omega_o$ 乘同一个常数，而它们的比值不变。$\chi_s$ 来自同样两个时刻的光程积分，$a_s,a_o$ 不变；因此 $D_A$ 与 $D_L$ 都不变，只是写成新仿射坐标的斜率改变了。

</div>

## 第二十章

[返回第二十章习题](20_comoving_redshift_drift_and_cosmographic_coefficients.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 对 $a\propto t^p$，有 $q=(1-p)/p$。$p=2/3$ 时 $q_o=1/2$，$G/H_o=(1+z)-(1+z)^{3/2}<0$，一次项为 $-z/2$。$p=2$ 时 $q_o=-1/2$，$G/H_o=(1+z)-(1+z)^{1/2}>0$，一次项为 $z/2$。两次展开都给 $G/H_o=-q_o z+O(z^2)$。同样在膨胀、同样有正红移，漂移的方向却隔着 $p=1$ 反转。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 对固定 $\chi_s$，积分给
$$
 \chi_s=\frac{e^{-Ht_s}-e^{-Ht_o}}{H},\qquad
 1+z=e^{Ht_o}e^{-Ht_s}=1+H\chi_s e^{Ht_o}.
$$
故 $z=H\chi_s e^{Ht_o}$，固定 $\chi_s$ 有 $\mathcal D_o z=Hz$、$\mathcal D_o^2z=H^2z$。式 (20.1) 中 $H_o=H_s=H$，也给 $(1+z)H-H=Hz$；式 (20.2) 中两个 $\dot H$ 都为零，余下同样是 $H^2z$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 光路给 $\chi_s=\int_{t_s}^{t_o}dt/t=\log(t_o/t_s)$。因此 $1+z=t_o/t_s=e^{\chi_s}$，固定 $\chi_s>0$ 时这是一个大于一的常数。发射时刻会随接收时刻后移，但两者保持相同的比例，所以年年接到的谱线有同一个红移，漂移为零。它与静态模型中红移本身为零不同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 令 $X=1+z>1$。因为 $H_o>0$，零漂移等价于 $X^2=(X^3+2)/3$。整理因式分解为
$$
                   X^3-3X^2+2=(X-1)(X^2-2X-2)=0 .
$$
非平凡正根是 $X=1+\sqrt3$，即 $z=\sqrt3$；另一个二次根 $1-\sqrt3<0$ 不在物理范围。比较时两量皆正，故漂移符号是 $-(X-1)(X^2-2X-2)$ 的符号。所以 $0<z<\sqrt3$ 为正，$z>\sqrt3$ 为负。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 将已知一次系数与 $-q_o$ 比较，得 $q_o=-1/4$。二次系数满足 $-\tfrac12(j_o-q_o^2)=-3/8$，所以 $j_o=3/4+1/16=13/16$。这些系数比较的是同一接收时刻的一族源：对每个共动源先测随接收时间的红移漂移，再按各源在这个时刻的红移标号。不是将同一源的红移关于时间连求一、二阶导数来直接读这两个数。

</div>

## 第二十一章

[返回第二十一章习题](21_distance_drift_and_same_source_experiments.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 式 (20.1) 给 $\mathcal D_o z=2H_o-3H_o=-H_o$。三种距离的对数漂移依次为
$$
        \mathcal D_o\log D_A=\tfrac32H_o,\quad
        \mathcal D_o\log D_M=H_o,\quad
        \mathcal D_o\log D_L=\tfrac12H_o .
$$
对恒定本征总光度，通量正比于 $D_L^{-2}$，故 $\mathcal D_o\log\mathcal F=-H_o<0$。源在变暗，但谱线红移值在减小；两者不是同一个观测量。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 幂律关系给 $H_s/(1+z)=H_o\sqrt{1+z}$。故 $\mathcal D_o\log\mathcal F=-2H_o(2-\sqrt{1+z})$，在 $z=3$ 为零。$z<3$ 时为负、会变暗；$z>3$ 时为正、会变亮。角直径距离的对数漂移却是 $H_o\sqrt{1+z}$，两侧始终为正。这里一阶通量漂移为零不是说整个光度距离曲线对红移也取驻值，因为求导时固定的是同一源。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 对物理长度恒定的尺，$d\log\ell_s/dt_s=0$，所以 $\mathcal D_o\log\vartheta=-H_s/(1+z)<0$。共动长度恒定时 $\ell_s$ 与 $a_s$ 同比例，故 $d\log\ell_s/dt_s=H_s$，角宽漂移恰为零。只要把两把尺在某次发射的物理长度选成相同，那么该次的 $\vartheta=\ell_s/D_A$ 就相同；漂移还依赖之后的尺自身如何变长，不能由瞬时角宽推出。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 用 (21.4) 得 $H_o=2\gamma-\gamma/2=3\gamma/2$，$H_s=2(1+z)\gamma$。光度距离的对数漂移为 $H_o+\mathcal D_o z/(1+z)=3\gamma/2-\gamma/2=\gamma$，也可用 $2H_o-H_s/(1+z)=3\gamma-2\gamma$ 核对。瞬时红移的具体读数是将发射端的尺度率还原到其时钟单位时所需的因子，不能省略。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 令 $X=1+z=1+H\chi_s e^{Ht_o}$，上章积分给 $a_s=e^{Ht_o}/X$。平直时 $S_K(\chi_s)=\chi_s$，所以
$$
           D_A=\frac{\chi_s e^{Ht_o}}{X},\qquad
           D_L=\chi_s e^{Ht_o}X .
$$
因为 $\mathcal D_o X=H(X-1)$，两者的对数导数分别是 $H-H(X-1)/X=H/X$、$H+H(X-1)/X=2H-H/X$。在该模型 $H_s=H_o=H$，恰核对 (21.2)；虽然 $H$ 常数，两个距离仍随观测时钟以不同速率改变。

</div>

## 第二十二章

[返回第二十二章](22_thin_lens_fermat_potential_and_point_mass_delays.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 在相同弧长参数下，第一条的 $\int\Phi\,d\ell$ 更小。旅行时间的一阶校正为 $-2c^{-3}\int\Phi\,d\ell$，所以第一条走得更久。给整个势加常量 $C$ 时，(22.3) 的积分被积函数中两个 $C$ 逐点相消；这项相对观测不读势的零点。完整度量下整个时间坐标的归一化另有约定，本题只比较统一约定下的一阶势延迟。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 直接对 $\log|\theta|$ 求梯度，得 $\nabla\psi=\theta_E^2\theta/|\theta|^2$，模为 $\theta_E^2/|\theta|$。除以 $D_{ds}/D_s$，物理偏折角的模就是 $4GM/(c^2D_d|\theta|)=4GM/(c^2\rho)$。把第十六章的几何单位质量读作 $GM/c^2$，并在弱场中取入射冲击参数的一阶近似 $\rho$，便与 $4M/b$ 一致；此处系数不包含那一章的二阶校正。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** $s=5/2$，故 $x_+=2$、$x_-=-1/2$。外像 Hessian 在径向和切向分别为 $5/4,3/4$，内像为 $5,-3$。由 (22.5)，归一化时差是 $15/8+\log 4$。还可直接代入 $\phi_y$ 检查：两几何项分别为 $1/8$（外像）和 $2$（内像），对数差则为 $\log 4$，晚像确为内像。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 取共线坐标；对 $\phi_u(x_\pm(u))$ 求导时，含 $x_\pm'$ 的项被驻点条件消掉，余项为 $u-x_\pm$。晚像减早像的导数于是为 $x_+-x_-=s$。归一化时差在 $u=0$ 的极限为零，所以它等于 $\int_0^u\sqrt{v^2+4}\,dv$。展开根号并积分给
$$
2u+\frac{u^3}{12}-\frac{u^5}{320}+O(u^7).
$$
这里根号在 $v=0$ 附近是偶函数，积分后没有偶次项。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** $y=0$ 的驻点方程为 $(1-|x|^{-2})x=0$；屏幕原点不在定义域内，所以驻点恰为 $|x|=1$。每个驻点的径向本征值为 $2$，沿圆周的切向本征值为零，Hessian 秩为一。像到源的局部映射在切向没有一阶变化，局部逆函数条件失败；不能把 $1/\det D^2\phi_0$ 当作一个普通有限面积比例。有限源或有限角分辨率需另建模型。

</div>

## 第二十三章

[返回第二十三章](23_projected_lens_density_and_mass_sheet_degeneracy.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 盘内 $m(r)=Kr^2$，盘外 $m(r)=KR^2$，故由 (23.2) 积分为
$$
\psi(r)=
\begin{cases}
K(r^2-R^2)/2,&0\le r\le R,\\
KR^2\log(r/R),&r\ge R.
\end{cases}
$$
在 $R$ 两式均为零，径向导数两侧均为 $KR$。密度在盘缘跳变并不使一阶偏折出现跳变。盘内不同位置之间的势差和整张均匀片相同；盘外的偏折按 $1/r$ 变，不能当成常面密度的线性偏折。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 换元直接积分给 $m(r)=2\kappa_0\sigma^2(1-e^{-r^2/(2\sigma^2)})$。还可以从平均式
$$
\frac{m(r)}{r^2}=2\int_0^1\kappa(rt)t\,dt
$$
看出：对每个固定的 $t>0$，被积函数随 $r$ 严格减小；平均值从 $r\downarrow0$ 的 $\kappa_0$ 连续降至无穷远的零。由 (23.2) 切向系数为零当且仅当平均值等于一，故正半径解唯一的充要条件是 $\kappa_0>1$；$\kappa_0=1$ 只给原点处的极限值。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 对 $\psi$ 的系数连乘，等于 $\lambda_2\lambda_1$；二次项系数是 $\lambda_2(1-\lambda_1)+(1-\lambda_2)=1-\lambda_2\lambda_1$。因此两个操作恰合成参数为 $\lambda_2\lambda_1$ 的同类变换；源角面积乘 $(\lambda_2\lambda_1)^2$，两像势差乘 $\lambda_2\lambda_1$。取 $\lambda_2=1/\lambda_1$ 就在代数上撤回原操作；中间模型是否处处非负是另一项物理约束。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 旧时差为 $20\cdot0.12=2.4$ 天，新费马势差为 $(4/5)\cdot0.12=0.096$。若保持原距离因子，新时差是 $1.92$ 天；若保持原时差，则取新因子 $20/(4/5)=25$ 天。任何同一非临界像的带符号面积放大率由旧值乘 $1/(4/5)^2=25/16$，而不更改其正负号。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 两个源面的物理要求分别为
$$
\Sigma'=\lambda_1\Sigma+(1-\lambda_1)\Sigma_{{\rm crit},1}
=\lambda_2\Sigma+(1-\lambda_2)\Sigma_{{\rm crit},2}.
$$
选择两个 $\Sigma$ 值不同的位置并相减，可消去常数项，得到 $\lambda_1=\lambda_2=\lambda$。代回任一位置后，由 $\Sigma_{{\rm crit},1}\ne\Sigma_{{\rm crit},2}$ 可知 $1-\lambda=0$。这个论证只排除了在共用区域同时精确满足两套质量片等式的修改；它没有排除满足不同约束的质量重分布、不同视场造成的不足信息，或观测误差下近似成立的退化。

</div>

## 第二十四章

[返回第二十四章](24_point_lens_with_external_shear_and_astroid_caustic.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $a=2/3,b=4/3$。横轴上的临界半径为 $1/\sqrt b=\sqrt3/2$，竖轴为 $1/\sqrt a=\sqrt{3/2}$。将四个临界点代入 (24.1)，得到源平面的尖点集合
$$
\left\{(\pm1/\sqrt3,0),\ (0,\pm\sqrt{2/3})\right\}.
$$
临界半径量的是像点到透镜的距离；尖点位置是同一个像点经过非恒等映射后读得的源位。即使两面坐标都用 $\theta_E$ 归一化，也没有要求两者的半径相等。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 轴上像满足 $2x_1^2-x_1-3=0$，故是 $(3/2,0)$、$(-1,0)$。它们的 $s$ 分别为 $4/9,1$，都小于 $b=4/3$，故 $a+s,b-s$ 都为正，均是极小像。离轴像在 $r^2=1/b=3/4$ 上，同时 $x_1=-u/(2\gamma)=-1/2$，得到
$$
(x_1,x_2)=(-1/2,\pm1/\sqrt2).
$$
代入 $\det DF_\gamma=-4\gamma b(x_2/r)^2<0$，这两个都是鞍像。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 若一个坐标非零，(24.1) 的对应系数必须为零。因 $a\ne b$，两坐标不能同时非零；四个解为 $(\pm1/\sqrt a,0)$ 和 $(0,\pm1/\sqrt b)$。横轴像的行列式是 $(2a)(b-a)=4a\gamma$；竖轴像的行列式是 $(a-b)(2b)=-4b\gamma$。带符号放大率之和由此为
$$
\frac{2}{4a\gamma}-\frac{2}{4b\gamma}=\frac{1}{ab}=\frac{1}{1-\gamma^2}.
$$
实际光通量应将像的面积大小（无符号）相加，鞍像的负号只记录局部朝向翻转，因此不能把它们的通量从其他像中扣掉。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** $\varphi=\pi/4$ 时 $\cos(2\varphi)=0$，故 $s_\gamma=\sqrt{1-\gamma^2}$；临界半径 $(1-\gamma^2)^{-1/4}$ 趋于一。因 $s_\gamma=1+O(\gamma^2)$，有 $(a-s_\gamma)/(2\gamma)\to-1/2$、$(b-s_\gamma)/(2\gamma)\to1/2$。于是源坐标除以 $2\gamma$ 的极限是 $(-1/(2\sqrt2),1/(2\sqrt2))$，即 (24.3) 在这个角度的读数。没有缩放的焦散源坐标则趋于原点，而像面临界半径仍趋于一。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** $\gamma=1$ 时 $a=0,b=2$，由 (24.1) 有 $F_1(R,0)=(-1/R,0)$。源点序列连同极限可包含在一个紧集中，但这些原像的半径 $R$ 无界，故不能用上一证明的同一有界环域收拢紧集上的原像。从这里能推出的是那一步紧性以及相应的像数推广不再适用；具体源可能仍有像，例如 $F_1(1,0)=(-1,0)$。

</div>

## 第二十五章

[返回第二十五章](25_cusp_fermat_reduction_signed_magnification_and_delay.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $P(q)=q(q^2-4)$，所以 $q=-2,0,2$；由 $p=u-q^2/2$ 得 $p=-6,-4,-6$。相对中间像的费马势，用 $q^4/4-2q^2$ 计算，为 $-4,0,-4$，两个外像同时到达。行列式 $P'(q)=3q^2-4$ 在外侧为 $8$，中间为 $-4$，所以带符号放大率为 $1/8,-1/4,1/8$，相加为零。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 在 $\varepsilon=0$ 有 $P(q)=q^3-3q+2=(q-1)^2(q+2)$，会合的是 $q=1$ 上的二重根。$\varepsilon>0$ 时两个近根为 $1\pm\sqrt{\varepsilon/3}+O(\varepsilon)$，间距主阶为 $2\sqrt{\varepsilon/3}$。由 (25.7)，势差的绝对值为 $4\varepsilon^{3/2}/(3\sqrt3)+O(\varepsilon^2)$。当 $\varepsilon<0$ 时，$v=-2+\varepsilon<-2$，超出三根区间 $-2<v<2$，只剩一个实像。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 当 $|z|$ 足够大时，
$$
\frac{1}{z-q_i}=z^{-1}+q_i z^{-2}+q_i^2 z^{-3}+O(z^{-4}).
$$
而 $1/P(z)=z^{-3}+O(z^{-5})$。比较 (25.5) 的 $z^{-2},z^{-3}$ 两项，分别得到 $\sum_iq_i\mathcal M(q_i)=0$ 和 $\sum_iq_i^2\mathcal M(q_i)=1$。若有重根，公式的简单部分分式就需替换，这组推导没有在重根上逐项定义放大率。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 在 $y_2=0$ 下，除去轴上的解 $q=0$，三次主部给 $q^2\sim-d/(\gamma\sqrt b)$，故一对离轴像出现于 $d<0$，即向焦散内部移动。精确公式是
$$
q^2=\frac1b-\frac{(u_0+d)^2}{4\gamma^2}
   =-\frac{d}{\gamma\sqrt b}-\frac{d^2}{4\gamma^2}.
$$
它验证了非零根的一阶尺度。$\gamma=0$ 时三次项系数 $-\gamma b^2$ 为零，尖点本身也随剪切消失；不能把除以该系数后的主部当成在 $\gamma=0$ 仍成立的模型。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 取 $q=hz$，驻点方程变成 $h^3(z^3-Az-B)=0$。设三个不同实根为 $z_i$，则 $q_i=h z_i$ 且 $p_i=h^2(-A-z_i^2/2)$。由 (25.3)，$\mathcal M_i=h^{-2}/(3z_i^2-A)$。在 (25.2) 代入缩放后，$W$ 等于
$$
h^4\left(\frac{z^4}{4}-\frac{Az^2}{2}-Bz-\frac{A^2}{2}\right).
$$
任意两像的势差恰是 $h^4$ 乘两个固定括号值之差；若括号值相等（例如 $B=0$ 的两个外像），势差恒为零，不能宣称每一对都具有严格非零的四次主项。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 令 $z=x-y$，二维复高斯积分（或极坐标直接积分）给 $\int_{\mathbb R^2}e^{-(\eta-\mathrm i w/2)|z|^2}\,d^2z=\pi/(\eta-\mathrm i w/2)$。所以
$$
F_\eta=\frac{w}{2\mathrm i(\eta-\mathrm i w/2)}
       =\frac{w}{w+2\mathrm i\eta}\longrightarrow1.
$$
这一步检查了前因子的相角，不只是检查 $|F|$。未加衰减时原积分不绝对可积，不能把积分的异相性忽略掉。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 写 $D=4\beta^{3/2}/3>0$。$t_+$ 的两个 Hessian 方向均正，$m_+=0$，势为 $T_0-D/2$；$t_-$ 有一个负方向，$m_-=1$，势为 $T_0+D/2$。两绝对几何振幅均为 $C=(2\lambda\sqrt\beta)^{-1/2}$。故强度为
$$
C^2|e^{-\mathrm i wD/2}-\mathrm i e^{\mathrm i wD/2}|^2
   =\frac{1+\sin(wD)}{\lambda\sqrt\beta}.
$$
相对相角是 $wD-\pi/2$；等于 $2\pi n$ 时亮，相差 $\pi$ 时暗（$n$ 为整数）。这些条纹是固定非退化几何像近似的结果；到折叠过渡区需改用 (26.4)。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** $w$ 与频率成正比。维持同量阶的 $\sigma=w^{2/3}\beta$，则源坐标宽度乘 $8^{-2/3}=1/4$。中心 Airy 值固定不为零，复振幅的模乘 $8^{1/6}=\sqrt2$，强度乘 $8^{1/3}=2$。一个是窄条中的局部点值，一个是位置宽度，二者都不能直接替代在全源面或所有像上的总积分。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 相位在 $t$ 方向的导数为 $t^2+b\geq b>0$。对紧支光滑振幅，用 $(\mathrm i w(t^2+b))^{-1}\partial_t$ 把导数从指数转到振幅上；每次积分都没有端点贡献，且固定 $b$ 时各阶出现的分母在支集上有界。因此任意做 $N+1$ 次，乘上 $w$ 的前因子后为 $O(w^{-N})$。若 $b=w^{-2/3}$，分母的下界退化，所得常数不能与 $w$ 无关；实际上 $\sigma=-1$ 落在 (26.4) 的 Airy 过渡区，并不是这个固定暗侧极限。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 令 $\phi$ 为与 $w$ 无关的 Morse 相位。对交叉项的因子，有
$$
\frac1{2B}\int_{w_0-B}^{w_0+B}e^{\mathrm i(w\Delta\mathcal T+\phi)}dw
=e^{\mathrm i(w_0\Delta\mathcal T+\phi)}
  \frac{\sin(B\Delta\mathcal T)}{B\Delta\mathcal T}.
$$
第一个正零点是 $B=\pi/|\Delta\mathcal T|$。此时完整带宽 $2B$ 等于单频扫描的一整条条纹周期；平均掉的是交叉项，不是两像各自的平均强度。实际通带非平顶或像振幅随频率明显变化时，须用实际权重重新积分。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 同时解 $\epsilon t^3+ut-v=0$ 与 $3\epsilon t^2+u=0$，得 $(u,v)=(-3\epsilon t^2,-2\epsilon t^3)$。把三次式乘以 $\epsilon$ 归一化后，它的判别式为 $-4(\epsilon u)^3-27v^2$。三不同实根恰对应 $\epsilon u<0,\ |v|<2(-\epsilon u/3)^{3/2}$。所以正四次项时尖点朝 $u<0$ 开口，负四次项时朝 $u>0$ 开口；$v=0$ 仍是两个朝向的对称轴。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** Gamma 积分给 $\mathcal P_-(0,0)=\Gamma(1/4)e^{-\mathrm i\pi/8}/\sqrt2$，相角 $-\pi/8$。$\lambda=2$ 使非临界 Gaussian 位相为 $+\pi/4$，(26.1) 的 $1/\mathrm i$ 再带来 $-\pi/2$，所以扣除公共传播相位后，复振幅主相角为 $-3\pi/8$（模 $2\pi$）。强度主项为 $\Gamma(1/4)^2 w^{1/2}/(8\pi)$。直接把负四次型换成正四次型而不变复相位，会得出不对的相干叠加。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 在对称截断区间内令 $s\mapsto-s$，四次与二次项不变，线性项换号；取极限即得 $B$ 的偶对称性。实参数下对 $\mathcal P_+(-A,-B)$ 整体取共轭，所有相位系数变号，正好得 $\mathcal P_-(A,B)$，故二者模相等，复值通常不相同。与远处额外像相加要用复振幅，还包含 $T_0$ 和非临界方向的公共相角；先求模会消去它们，无法再复原交叉项。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 令 $t=t_0+h$，除常量后的相位为 $-\Delta v\,h+t_0h^3+h^4/4$。代 $h=(3wt_0)^{-1/3}s$，其乘 $w$ 后为
$$
\frac{s^3}{3}-\sigma s+
\frac{s^4}{4\cdot 3^{4/3}(wt_0^4)^{1/3}},
\qquad \sigma=\frac{w^{2/3}\Delta v}{(3t_0)^{1/3}}.
$$
在有界 $s,\sigma$ 上，$wt_0^4\gg1$ 才足以把最后一项当成小校正。它解释了为什么固定折叠点可以用 Airy 变量，而 $t_0$ 与频率同时逼近尖端时不一定可以。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 固定缩放坐标中的源族形状时，$u,v$ 的宽度分别乘 $2^{-1/2}$ 与 $2^{-3/4}$，面积乘 $2^{-5/4}$。要保持归一化总亮度，$S_w$ 的密度前因子必须乘 $2^{5/4}$。若改成固定单位面积亮度，例如 $S_w=I_0p(w^{1/2}u,w^{3/4}v)$ 且 $I_0$ 不随频率变，则固定缩放窗内的面积是 $O(w^{-5/4})$，点强度是 $O(w^{1/2})$，其局部总强度至多 $O(w^{-3/4})$。若缩放亮度与非零的 Pearcey 强度相交且 $a_0\ne0$，(27.6) 给同阶非零首项。不是把这个窗口的衍射缩放延伸到其它像或整个固定大小的源。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 减去 $T_{\min}(y)$ 相当于在整个积分中提出 $e^{-\mathrm i w T_{\min}(y)}$，它的模为一。故对准峰与任何单一源点的总相干强度不变；两条路径都获得同一个相角改动，路径之间的相位差与条纹也不变。若要比较不同源点的复振幅，不能任意当所有源点的这个公共因子都相同。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** $x$ 为实数，$\Gamma(1-\mathrm i x)$ 是 $\Gamma(1+\mathrm i x)$ 的共轭。反射公式给 $\Gamma(\mathrm i x)\Gamma(1-\mathrm i x)=\pi/(\mathrm i\sinh(\pi x))$；将左边第一因子乘 $\mathrm i x$ 并用递推式得所求恒等式，$x=0$ 用连续极限。对准时取 $x=w/2$ 并乘 (28.2) 指数的模平方 $e^{\pi w/2}$，得到 (28.3)。当 $w\downarrow0$，$1-e^{-\pi w}=\pi w-(\pi w)^2/2+O(w^3)$，故 $|F|^2=1+\pi w/2+O(w^2)$；当 $w\to\infty$，分母趋一，$|F|^2\sim\pi w$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 置 $a=\mathrm i w/2$、$z=\mathrm iwy^2/2$。零阶和一阶级数项是 $1+az=1-w^2y^2/4$。当 $|a|\leq1$ 时，$|(a)_n|\leq |a|\,n!$（$n\geq1$），故 $n\geq2$ 的和绝对值不超过 $|a|\sum_{n\geq2}|z|^n/n!=O_y(w^3)$。又 $\Gamma(1-\mathrm i w/2)\to1$，$\pi w/4\to0$，$w\log(w/2)\to0$，故指数前因子也趋一。虽然对数自身趋向负无穷，它前面的 $w$ 使相位并不发散。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 限制在第一近轴条纹的缩放下，暗环的源面无量纲半径趋近 $j_{0,1}/w$ 的尺度；若以物理角表示，就是爱因斯坦角乘 $j_{0,1}/w$。在 $y=j_{0,1}/w$，(28.4) 给 $w^{-1}|F|^2\to0$，所以强度为 $o(w)$，比对准点的 $O(w)$ 主峰小一个渐近阶。这里的极限零点不自动是有限频率的复振幅精确零点，有限频率修正可以留下残余亮度。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** $\sqrt{y^2+4}=2+y^2/4+O(y^4)$ 且零点的到达势差为零，所以 $\Delta\mathcal T=2y+y^3/12+O(y^5)$。取 $y=s/w$，当 $s$ 固定，$w\Delta\mathcal T=2s+s^3/(12w^2)+O_s(w^{-4})$。Bessel 远离中心的渐近强度正比于 $\cos^2(s-\pi/4)$，交叉因子是 $\cos(2s-\pi/2)$；其中 $2s$ 即两像时差相位，$-\pi/2$ 为相对 Morse 相位。要比较这个振荡，应在归一化函数中再考察大 $s$，不能忽视两个极限的次序。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 小 $R$ 时 $J_0=1-R^2/4+O(R^4)$，$J_1=R/2+O(R^3)$，所以右端为 $\pi[1-R^2/4+O(R^4)]$。大 $R$ 时令 $\vartheta=R-\pi/4$，则 $J_0=\sqrt{2/(\pi R)}\cos\vartheta+O(R^{-3/2})$，$J_1=\sqrt{2/(\pi R)}\sin\vartheta+O(R^{-3/2})$。二者平方相加，$\cos^2\vartheta+\sin^2\vartheta=1$，故为 $2/R+O(R^{-2})$。这样在积分强度中，单个点源的首阶振荡零点被径向平均掉了。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 代 $R=j_{0,1}$，极限 $w^{-1}\overline\mu_{\rm wave}$ 为 $\pi J_1(j_{0,1})^2>0$。理由是 $J_0'=-J_1$；若在正半径上 $J_0$ 与 $J_1$ 同时零，则 $J_0$ 在其二阶 Bessel 方程中的值与导数同为零，局部唯一性迫使是恒零解，与 $J_0(0)=1$ 冲突。暗的是圆边上那一圈归一化点源，平均时还包含较亮的内盘。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 新源置于 $\lambda y$。直接展开，
$$
\tfrac12|x-\lambda y|^2-\tfrac{1-\lambda}{2}|x|^2
    =\tfrac\lambda2|x-y|^2+\tfrac{\lambda^2-\lambda}{2}|y|^2.
$$
对 $x-y$ 加平移的 Abel 衰减因子，二次积分为 $\pi/(\eta-\mathrm i w\lambda/2)$；移去正则化后乘 (26.1) 的前因子给 $\lambda^{-1}e^{\mathrm i w C_\lambda(y)}$。若使用像面零点的衰减因子，完成平方产生的附加因子在 Abel 极限也趋向一，可从带线性项的 Gaussian 配方直接核对。于是振幅的模放大 $3/2$，强度放大 $9/4$，像位仍在 $x=y$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 若 $T_*$ 固定，变换后原波谱被采样在 $\lambda w$；相对条纹周期在实际频率单位里除以 $\lambda$，另有强度乘 $\lambda^{-2}$ 与相位加 $w C_\lambda(y)$。若令新的 $w'=2\pi\nu T_*/\lambda=w/\lambda$，则 $\lambda w'=w$，谱的形状恢复原样，但复振幅仍乘
$$
\lambda^{-1}e^{2\pi\mathrm i\nu (T_*/\lambda) C_\lambda(y)}.
$$
整体振幅需要独立本征幅度（或未放大通量）才能辨认，线性相位相当于整体到达时刻，需要绝对时标才与任意选择的发射时刻区分。时间刻度未知时，不能把未观测到频谱横轴变化直接解读为 $\lambda=1$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 用 (29.4) 的强度等式，在平均中令 $y'=\lambda y$，二维面积元乘 $\lambda^2$，恰好与 $S_\lambda(\lambda y)=\lambda^{-2}S(y)$ 抵消。因此
$$
\int S_\lambda(y')|F_\lambda(w,y')|^2 d^2y'
   =\lambda^{-2}\int S(y)|F(\lambda w,y)|^2d^2y.
$$
若源角直径及其角密度固定，换元后的权是 $\lambda^2 S(\lambda y)$ 而不再是 $S(y)$，入射剖面在变换中也改变响应，不能只把原平均的频率改名就结束。是否能据此唯一确定质量片仍依赖已知亮度剖面、频段、时间尺度与其它模型参数。

</div>

## 第三十章

[返回第三十章习题](30_schwarzschild_fall_from_rest_and_proper_time.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1 解。** 对径向 Lagrange 函数，$\partial_{\dot r}L=-F^{-1}\dot r$、$\partial_rL=F'\dot t^2/2+F'\dot r^2/(2F^2)$。Euler–Lagrange 式推出
$$
 \ddot r=\frac{F'}{2F}(\dot r^2-F^2\dot t^2)
         =-\frac{F'}2,
$$
最后用了固有时归一。因 $F'=r_s/r^2>0$，释放瞬间加速度朝向更小的 $r$；仅在该时刻 $\dot r=0$，并没有使整条曲线保持在同一半径。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2 解。** 在 $r_0=2r_s$ 时 $C=\sqrt2\,r_s$，$\eta_s=\pi/2$。由 (30.3)，释放到地平线为 $C(\pi/2+1)$，地平线到 $r\downarrow0$ 为
$$
                 C\pi-C(\pi/2+1)=\sqrt2\,r_s(\pi/2-1).
$$
后一个较短，因为常数 $C$ 相同而括号少了二。区别的是落体的固有时，不是外部静态钟走到地平线所需时间。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3 解。** 对 $E=1$，向内积分的正时间差为
$$
     \int_0^{r_s}\sqrt{r/r_s}\,dr=\frac{2r_s}3 .
$$
上一题落体在 $r_0=2r_s$ 静止，$E=1/\sqrt2<1$；同一半径上它的 $|\dot r|=\sqrt{E^2-F}$ 小于本题的径向速率，因而后段固有用时更长。初始能量不一样即使比较同样的两个半径，答案也不必相同。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4 解。** 对外部落体，$w^2=E^2-F$，故
$$
        \frac{dt}{dr}+\frac1F
        =\frac{w-E}{F w}
        =-\frac{1}{w(E+w)}\longrightarrow -\frac1{2E^2}.
$$
这个有界项的积分在地平线附近也有限。留下的 $-1/F=-1-r_s/(r-r_s)$ 积分产生 $-r_s\log[(r-r_s)/r_s]$，因此外部 $t$ 的对数发散不会被有界积分取消。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5 解。** 在地平线 $F=0$，并且无角速度，所以给定度量的二次型极限是
$$
 F\dot v^2-2\dot v\dot r \longrightarrow
       -2\cdot\frac1{2E}\cdot(-E)=1.
$$
在时间正号约定下，值一正是以固有时参数化的单位类时。$\dot v$ 和 $\dot r$ 同时有限，可与第十三章的非退化延拓图共同使用。

</div>

## 第三十一章

[返回第三十一章习题](31_radial_light_frequency_for_falling_observers.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1 解。** 取 $e_0=F^{-1/2}\partial_t$、$e_1=F^{1/2}\partial_r$，配对分别为 $+1,-1$，且相互正交。光的向量可写作 $k=(\epsilon/\sqrt F)(e_0+\sigma e_1)$；落体 $U=(E/\sqrt F)(e_0-(w/E)e_1)$。两者配对时径向分量先由负号度量相乘，所以
$$
 g(k,U)=(\epsilon/\sqrt F)(E/\sqrt F)(1+\sigma w/E)
       =\epsilon(E+\sigma w)/F .
$$
入射 $\sigma=-1$ 时运动因子减小而非增大。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2 解。** 入射式为 $\omega_-=\epsilon/(1+\sqrt{r_s/r})$，故极限 $\epsilon/2$。静态接收者在同半径的读数却是 $\epsilon/\sqrt F$，趋于无穷。后者依赖在各个半径放置不同的静态钟，其参考系和落体的速度关系也随半径改变，不能替代落体读数。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3 解。** 发射端给 $\epsilon=\omega_{\mathrm e}(E-w)$；接收静态钟 $\omega_R=\epsilon/\sqrt{F(r_R)}$，故频率比为 $(E-w)/\sqrt{F(r_R)}$。当 $\Delta\downarrow0$，用 $E-w=F/(E+w)$、$F\sim E\Delta/r_s$、$w\to E$，得到
$$
           \frac{\omega_R}{\omega_{\mathrm e}}
                 \sim\frac{\Delta}{2r_s\sqrt{F(r_R)}}.
$$
有限接收半径仅改这一共同标度，未改趋零的一阶幂。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4 解。** 松手的一瞬间 $w=0$、$E=\sqrt{F(r_0)}$，所以 (31.3) 给 $\omega_\infty/\omega_{\mathrm e}=\sqrt{F(r_0)}$。这和第十三章在接收半径趋无穷的静态频率比相同。两条世界线后续加速度不同，不影响在交点具有同一瞬时四速度时的频率读数。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5 解。** 两标签中共同的 $C_0$ 和距离标尺 $r_s$ 消掉，剩
$$
   u_{\rm ret}(\Delta/2)-u_{\rm ret}(\Delta)
      =-2r_s\log(1/2)+O(\Delta)
      \longrightarrow 2r_s\log 2 .
$$
两次本地发射只间隔 $\Delta/2\to0$，远处到达却还隔一个正时间。有限半径静态钟的固有间隔需再乘 $\sqrt{F(r_R)}$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 在测地线族中参数偏导交换，由无挠性 $\nabla_UY=\nabla_YU$。再用 $\nabla_UU=0$，
$$
 \nabla_U^2Y=\nabla_U\nabla_YU
   =R(U,Y)U+\nabla_Y\nabla_UU=R(U,Y)U.
$$
对于 $Y=cU$（$c$ 恒定），左端为零，右端由曲率对前两个输入反对称也为零。这种切向场描述同一条轨道上重选时标原点的无穷小变化，不是与 $U$ 正交的空间分离，不能据它的零值推断潮汐为零。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** $\dot v=1/(E-\dot r)=1/(2E)$。写 $u=1/(2E)$，两向量的 $(v,r)$ 分量为 $(u,-E)$、$(u,E)$。地平线上 $g(A,B)=-(A^vB^r+A^rB^v)$，所以
$$
 g(U,U)=2uE=1,\qquad g(U,e_1)=-uE+Eu=0,\qquad g(e_1,e_1)=-2uE=-1 .
$$
虽然地平面在外部 $t$ 图内有坐标奇性，在这张图里归一的两个径向向量仍完全良定。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** (32.1) 中的三个系数只依赖 $r_s,r$，两条参考线在同一 $r$ 上读数完全相同。然而按各自的固有时读数，$\dot r=-\sqrt{E^2-1+r_s/r}$。例如取共同初始半径 $r_0>r_s$、$E=1$ 与 $E=\sqrt2$，二者初始 $\dot r$ 不同。径向潮汐系数在各自时钟下的初始斜率是 $-3r_s\dot r/r_0^4$，也不同。相同的逐半径系数并不意味着相同的时间函数。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** $T-EU$ 的两分量为 $(1-E\dot v,-E\dot r)$；由 $(E-\dot r)\dot v=1$，前者为 $-\dot r\,\dot v$，所以它是 $-\dot r e_1$ 且空间正交。$T$ 生成等距变换，沿参考测地线由这族等距变换求导，便是 Jacobi 场；$EU$ 因 $E$ 恒定而也是 Jacobi 场，故差仍满足方程。静止释放的瞬间 $\dot r=0$，差场在那里为零，但其协变导数为
$$
 -\ddot r\,e_1-\dot r\,\nabla_Ue_1=\frac{r_s}{2r_0^2}e_1 ,
$$
并不为零。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 由 $v=t+r_*$ 且 $r_*'=1/F$，有 $U^t=\dot v-\dot r/F=E/F$，$e_1^t=\dot v-E/F=\dot r/F$。因此
$$
 U=\frac{E}{\sqrt F}\,u_0+\frac{\dot r}{\sqrt F}\,u_1,\qquad
 e_1=\frac{\dot r}{\sqrt F}\,u_0+\frac{E}{\sqrt F}\,u_1.
$$
两系数 $A=E/\sqrt F>0$、$B=\dot r/\sqrt F$ 满足 $A^2-B^2=1$；写 $A=\cosh\chi,\ B=\sinh\chi$ 即是保持时向和径向取向的 Lorentz 推动。$r\downarrow r_s$ 时 $A\to+\infty,B\to-\infty$，静态架无法继续为地平线处的静态观察者；入射图中这两个向量的分量却趋于 $(1/(2E),-E)$ 和 $(1/(2E),E)$。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解。** 积分 $\sqrt r\,(-dr)=\sqrt{r_s}\,d\tau$ 至 $\tau_*$，得 $2r^{3/2}/3=\sqrt{r_s}s$。因此径向系数 $r_s/r^3=4/(9s^2)$，横向系数为 $-2/(9s^2)$。代入 $s^p$，径向根为 $(-1/3,4/3)$，横向根为 $(1/3,2/3)$。只有径向 $s^{-1/3}$ 无界；另三种均趋零。某初值会不会无界，取决于径向解中这一支的系数是否为零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解。** 令 $\lambda=s/s_0$。径向写成 $x/x_0=A\lambda^{-1/3}+B\lambda^{4/3}$，初始值与初始导数要求 $A+B=1$、$-A+4B=0$，故 $A=4/5,B=1/5$。横向写成 $y/y_0=C\lambda^{1/3}+D\lambda^{2/3}$，要求 $C+D=1,C+2D=0$，故 $C=2,D=-1$；对 $z/z_0$ 同样。计算体积领先项，三个指数相加为 $-1/3+1/3+1/3=1/3$，系数为
$$
 \frac45\cdot2\cdot2\,x_0y_0z_0=\frac{16}5\,x_0y_0z_0.
$$

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解。** 只保留径向衰减模态，归一解必须为 $x=x_0\lambda^{4/3}$，所以 $\dot x(\tau_0)=-4x_0/(3s_0)$。只保留横向较快衰减模态，须有 $y=y_0\lambda^{2/3}$，故 $\dot y(\tau_0)=-2y_0/(3s_0)$。负号来自 $d\lambda/d\tau=-1/s_0$。反过来具有这些初值的纯模态已经满足 ODE，按唯一性，另一支确实不出现。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解。** 定义 $W(u,v)=u\dot v-\dot u\,v$。若 $v=u h$，则 $W(u,v)=u^2\dot h$。在径向，积分的 $\tau$ 是下限，所以 $W(X_1,X_2)=-1$；在横向，$\tau$ 是上限，故 $W(Y_1,Y_2)=+1$。横向的固定下限换成另一点，只给积分增加一个常数，于是第二支只加了第一支的恒定倍数；这不会改变生成空间。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解。** 静止释放时 $\dot r(\tau_0)=0$，两支归一化横向解 $y/y_0=z/z_0=r/r_0$ 既满足方程，又满足一开始相对速度为零，由唯一性为所求解。它们均与正倍数的 $s^{2/3}$ 等价。径向 $x_0>0$ 时，由 $\ddot x=(r_s/r^3)x$、初始导数零，$x$ 在所有剩余正半径段上不小于 $x_0$，不能是纯 $X_2$。故 $x$ 与正倍数的 $s^{-1/3}$ 等价，乘三项得
$$
 |xyz|\sim C s^{2/3+2/3-1/3}=Cs,\qquad C>0.
$$
仅看方程系数的符号，无法知道横向的较慢模态恰因这组初值而消失。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 固定半径的观察者有 $a^r=F'/2=M/r^2-\Lambda r/3$，所以加速度为零当且仅当 $r=r_m=(3M/\Lambda)^{1/3}$。这正是 $F$ 的唯一极大点，在双视界时位于正区间内部。在 $r<r_m$ 的一侧，维持固定半径所需的加速度沿 $r$ 增大方向；在 $r>r_m$ 的一侧，沿 $r$ 减小方向。这里说的是静止世界线的四加速度方向，不是自由落体在自身坐标系中的固有加速度。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 从静态区靠近 $r_b$ 时，$F'(r_b)>0$，故 $r_*\sim\log(r-r_b)/F'(r_b)\to-\infty$。靠近 $r_c$ 时，$F'(r_c)<0$，故 $r_*\sim\log(r_c-r)/F'(r_c)\to+\infty$。变换成 $(v,r)$ 后，径向度规矩阵是 $\begin{pmatrix}-F&1\\1&0\end{pmatrix}$，行列式恒为 $-1$，故两根处都不会因为 $F=0$ 而退化。球面部分在 $r>0$ 也是正常的，极点只是普通球坐标的图册问题。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 在小根令 $r_b=2M h$，则根方程为 $h-1=(4\Lambda M^2/3)h^3$。在 $M=0,h=1$ 附近可隐式求解，$h=1+O(\Lambda M^2)$，代回可得 $r_b=2M+O(\Lambda M^3)$，所以首项为 $2M$。大根在 $M=0$ 时取 $R=\sqrt{3/\Lambda}$。在此点，$F_M=-2/R$、$F_r=-2/R$，由隐式求导 $dr_c/dM=-F_M/F_r=-1$，故 $r_c=R-M+O(M^2)$（固定 $\Lambda$）。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 第三根为 $-(r_b+r_c)$，比较三次式的一次项给 $r_b^2+r_b r_c+r_c^2=3/\Lambda$。由于 $r_b\ne r_c$，左边等于 $3r_b r_c+(r_c-r_b)^2$，严格大于 $3r_b r_c$，于是 $r_b r_c<1/\Lambda$。而
$\kappa_b-\kappa_c=(r_b+r_c)(1/(r_b r_c)-\Lambda)/2$，所以必为正。在这族中，同一时间轴归一的两者不能在两个不同的正单根上相等；等号条件要求根合并。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** $F(r_m)$ 大于任意其他静态半径的 $F(r_o)>0$。故 $\omega_o/\omega_s=\sqrt{F(r_m)/F(r_o)}>1$，即由中点最高的 $F$ 往任一侧接收都表现为蓝移。若 $r_o$ 趋近视界，这个比值趋于无穷；但静止四速度的因子 $1/\sqrt F$ 也在发散，固定半径的 Killing 轨道在视界变成零方向，根上不存在对应的单位类时静止观察者。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1　解。** 三根积为 $(r_0-\delta)(r_0+\delta)(-2r_0)=-6M/\Lambda$，故 $M=(\Lambda/3)r_0(r_0^2-\delta^2)$。用 $r_0^2=\Lambda^{-1}-\delta^2/3$，可写
$$
 \frac{M}{M_e}=\sqrt{1-\Lambda\delta^2/3}\,(1-4\Lambda\delta^2/3)
             =1-\frac32\Lambda\delta^2+O(\delta^4).
$$
因 $M_e=1/(3\sqrt\Lambda)$，于是 $M_e-M\sim(\sqrt\Lambda/2)\delta^2$，根距 $2\delta$ 缩成一半时，质量差按首项约缩成四分之一。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2　解。** 令 $y=uX$，逐项相乘 $\sqrt{1+y}$ 与 $(1+y/3)^{-1/2}$，得
$$
 a_\delta^{-1/2}=1+\tfrac13 uX-\tfrac16u^2X^2+O(u^3).
$$
实际上在 $|u|\le1/2$ 可一致展开到三次，三次项也是关于 $X$ 的奇函数；它与一次项都不贡献对称积分。又 $\int_{-1}^1(1-X^2)^{-1/2}dX=\pi$、$\int_{-1}^1X^2(1-X^2)^{-1/2}dX=\pi/2$，故
$$
 L_\delta=\frac{\pi}{\sqrt\Lambda}\left(1-\frac{u^2}{12}+O(u^4)\right).
$$
在足够近的非退化情形，它从低于该有限长度的一侧逼近。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3　解。** 时间部分变为 $-\Lambda(1-X^2)a_\delta(X) C^{-2}\delta^{2-2p}d\widetilde T^2$。在固定的内点，除 $\delta$ 的幂以外，其余系数趋于非零值。$p<1$ 时趋零；$p>1$ 时发散；只有 $p=1$ 保持有限非零。$C=\Lambda$ 的选择只是使两个径向系数共享 $1/\Lambda$ 的方便归一。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4　解。** 有
$$
 \frac{dF}{dr}=\Lambda\delta[-2X a_\delta(X)+(1-X^2)a_\delta'(X)] .
$$
故在 $X=-1,+1$ 分别给正、负斜率，半斜率大小为 $\Lambda\delta a_\delta(\mp1)$。中点的 $\sqrt{F(r_0)}=\sqrt\Lambda\,\delta$，以其静止钟归一就是将半斜率除以这个因子，成为 $\sqrt\Lambda\,a_\delta(\mp1)\to\sqrt\Lambda$。这里是两个共同归一的极限，不是给每条视界单独任意选一根时间轴后再比较。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5　解。** 在 $f>0$ 的区间，非零 Christoffel 分量为
$\Gamma^T_{TX}=\Gamma^T_{XT}=f'/(2f)$、$\Gamma^X_{TT}=ff'/2$、$\Gamma^X_{XX}=-f'/(2f)$。代入 Ricci 公式得 $R_{TT}=ff''/2$、$R_{XX}=-f''/(2f)$，交叉项为零，故标量为 $-f''$。代 $f=1-X^2$ 得未缩放的标量为二；将度规乘 $\Lambda^{-1}$ 后，标量变为 $2\Lambda$，二维 Ricci 因而等于 $\Lambda$ 乘缩放后的度规。半径 $\Lambda^{-1/2}$ 的二球面也有 Gaussian 曲率 $\Lambda$，其 Ricci 也是 $\Lambda$ 乘球面度规。乘积的混合 Ricci 分量为零，所以整个 (35.2) 满足 $R_{\mu\nu}=\Lambda g_{\mu\nu}$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** 环向和时间部分为 $\tfrac12(g_{tt}\dot t^2+2g_{t\phi}\dot t\dot\phi+g_{\phi\phi}\dot\phi^2)$，交叉项的因子二来自对称的 $t\phi$ 与 $\phi t$ 两项。固定半径时，径向方程要求此部分对 $r$ 的偏导数为零；除以 $\dot t^2/2$，并用 $\Omega=\dot\phi/\dot t$，得到
$$
 -2/r^2+4a\Omega/r^2+(2r-2a^2/r^2)\Omega^2=0 .
$$
乘 $r^2/2$ 后解二次式，有 $\Omega=(-a\pm r^{3/2})/(r^3-a^2)$，分别化简为 $1/(r^{3/2}+a)$ 与 $-1/(r^{3/2}-a)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** 令 $L=u^t(g_{t\phi}+g_{\phi\phi}\Omega)=0$，给 $\omega_{\rm z}=-g_{t\phi}/g_{\phi\phi}=2a/(r^3+a^2r+2a^2)$。在 $r=r_+$，$\Delta=0$ 意味 $a^2=2r_+-r_+^2$，分母化为 $4r_+$，角速度极限为 $a/(2r_+)$。但是 $\partial_t+\omega_{\rm z}\partial_\phi$ 的范数平方为 $-\Delta/g_{\phi\phi}$，趋到零而不是一个负数；环周世界线的类时归一化在那里退化，所以不能把极限当作停在视界上的类时观察者。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** $a=0$ 时 $D_\sigma=\sqrt r(r-3)$，且 $x^{3/2}\sqrt{D_\sigma}=r\sqrt{r-3}$。因此 $u^t=\sqrt{r/(r-3)}$、$E=(r-2)/\sqrt{r(r-3)}$、$L=\sigma r/\sqrt{r-3}$。类时要求 $r>3$。在 $r=3$ 圆轨道的切向量范数变为零，给出光子圆轨道；两种绕行方向有同一个半径。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 将 $x=\sqrt2$ 代入同向根条件，$D_+=-\sqrt2+2a$，故 $a=1/\sqrt2$。对应 $r_+=1+1/\sqrt2<2$，确在外区。反向分支在该半径的 $D_-=-\sqrt2-2a=-2\sqrt2<0$，且 $D_-$ 在物理区单调递增，故反向光子轨道位于更大的半径。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** $L=u^t g_{\phi\phi}(\Omega-\omega_{\rm z})$，其中未来方向的 $u^t>0$、$g_{\phi\phi}>0$。在 (36.4) 中，$x^4-2\sigma a x+a^2=(a-\sigma x)^2+x^2(x^2-1)>0$，所以 $L$ 的符号恰为 $\sigma$。由此同向 $\Omega_+>\omega_{\rm z}$、反向 $\Omega_-<\omega_{\rm z}$。一般观察者的坐标角速度可以为正却低于 $\omega_{\rm z}$，说明两种符号不是定义上等价的。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解。** 设 $\zeta=E^2-1,\ B=a^2\zeta-L^2,\ P=\zeta r^3+2r^2+Br+2(L-aE)^2$。展开 (37.1) 给 $\mathcal R=rP$。圆轨道上 $\mathcal R=\mathcal R'=0$，由 $r>0$ 得 $P=P'=0$，所以 $\mathcal R''=2P'+rP''=r(6\zeta r+4)$。沿圆轨道族改变半径时，两个守恒量也跟着变，$\mathcal R$ 会一直为零；这样漏掉的是同一组守恒量下的径向势曲率，也漏掉恢复和失稳的区别。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解。** $a=0$ 时 $D_\sigma=x(x^2-3)$，物理的光子边界为 $r=3$。径向稳定因子是 $1-6/r$，故 ISCO 半径为 $6$。在 $r=8$ 该因子等于 $1/4$，所以 $\kappa_r/|\Omega|=1/2$。小径向振荡的一周期约为 $2\pi/\kappa_r$，同一时间内的角周数为 $|\Omega|/\kappa_r=2$；绕行正负只改变转动方向，不改变这个计数。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解。** 设 $P(r,a)=r^2-6r+8\sigma a\sqrt r-3a^2$，在 $(6,0)$ 处有 $P_r=6$，$P_a=8\sigma\sqrt6$。隐式微分得到 $dr/da=-P_a/P_r=-4\sigma\sqrt6/3$。因此
$$
                   r_{\rm ms,\sigma}=6-\frac{4\sqrt6}{3}\sigma a+O(a^2).
$$
同向分支向内移，反向分支向外移。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解。** 在 $a=1$ 时同向式为 $(x-1)^3(x+3)$。代入 $a=1-\delta,\ x=1+e$，把增量 $-8\delta x+6\delta-3\delta^2$ 加进去，得 $(4+e)e^3=(2+8e)\delta+3\delta^2$。根 $x$ 趋向 $1$，故 $e^3/\delta\to1/2$，并且 $r_{\rm ms,+}-1=2e+e^2\sim (4\delta)^{1/3}$。而 $r_+-1\sim\sqrt{2\delta}=o(\delta^{1/3})$，相减保留同一个领先项。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解。** $a=1$ 时
$$
             F_-(x)=x^4-6x^2-8x-3=(x+1)^3(x-3).
$$
子极限的反向根在 $x>\sqrt6$；它们也一致有界，例如 $F_-(\sqrt{10})=40-8a\sqrt{10}-3a^2>0$，所以根在 $\sqrt{10}$ 以内。令 $a\uparrow1$，任意极限点都在该区间内且必须使极限多项式为零，只有 $x=3$，故半径趋于 $9$。坐标半径的差不是固有距离，后者还要选定空间切片并用其诱导度规积分。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

在 $2\Sigma H$ 中，三个系数依次为
$$
 E^2:\ -\frac{(r^2+a^2)^2}{\Delta}+a^2\sin^2\vartheta,\qquad
 E L_z:\ \frac{2a(r^2+a^2)}{\Delta}-2a=\frac{4aMr}{\Delta},\qquad
 L_z^2:\ \frac1{\sin^2\vartheta}-\frac{a^2}{\Delta}.
$$
所以与动量有关的部分可以配成一个整体的径向负平方和一个单独的角向正平方；$E,L_z$ 都守恒，两部分只共享这些常数。再加上 $\Delta p_r^2$、$p_\vartheta^2$ 即得分离式。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$A=0$ 与 $A^2=\Delta B$ 会推出 $B=0$，因为在外视界外 $\Delta>0$。但 $B=\mathcal K/E^2$ 是两个实平方之和，故 $p_\vartheta=0$、$\xi=a\sin^2\vartheta$。这样 $A=r_0^2+a^2\cos^2\vartheta>0$，矛盾。于是先用 $B=A^2/\Delta$ 代进 $4r_0A=\Delta'B$ 并约去非零 $A$，得 $A=4r_0\Delta/\Delta'=2r_0\Delta/(r_0-M)$；再代回第一式得 $B=4r_0^2\Delta/(r_0-M)^2$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

常数不随求导改变，因此 $\mathcal R''=4A+8r_0^2-2B$。将 (38.4) 代入，
$$
 \mathcal R''=8r_0\left[r_0-\frac{M\Delta(r_0)}{(r_0-M)^2}\right]
             =8r_0\left[r_0-M+\frac{M(M^2-a^2)}{(r_0-M)^2}\right].
$$
第二步用 $\Delta(r_0)=(r_0-M)^2-(M^2-a^2)$。令 $z=r-r_0$，在离开的分支上 $z_\tau=\sqrt{\mathcal R''(r_0)/2}\,z+O(z^2)$（对左右分别选外离的正负根）。因此线性扰动按 $e^{\sqrt{\mathcal R''(r_0)/2}\,\tau}$ 增长。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

(38.3) 在外部的分母非零，由 $\eta=0$ 得 $r(r-3M)^2=4Ma^2$。写 $r=3M+a v$，则 $(3M+a v)v^2=4M$，两近 $3M$ 的根有 $v=\pm2/\sqrt3+O(a/M)$；第三个靠近零，约为 $4a^2/(9M)$，不在外视界外。因此外部两支为 $3M\mp2a/\sqrt3+O(a^2/M)$。由 $\xi=-(9M/2)v+O(a)$，半径偏小一支的 $L_z/E$ 为正，顺自旋；偏大一支为负，逆自旋。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

取 $r=0$，$\mathcal R(0)=a^2(a-\xi)^2-a^2B=-a^2\eta$，所以 $d=-a^2\eta/r_0^2$。视界处 $\Delta=0$，故 $\mathcal R(r_+)=(r_+^2+a^2-a\xi)^2\ge0$；因 $r_+\ne r_0$，这也意味着二次因子在 $r_+$ 非负。其导数 $2(r+r_0)$ 在外部为正，故在 $r_+<r<r_0$ 二次因子严格正，而 $(r-r_0)^2$ 也严格正，不会出现第二道禁区。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

在远处，横向和纵向小角度分别近似为 $-p_{\hat\varphi}/E_{\rm obs}$、$p_{\hat\vartheta}/E_{\rm obs}$（弧度，无量纲）。乘回 $r_{\rm obs}$，再用 $p_{\hat\varphi}\sim L_z/(r_{\rm obs}\sin\iota)$、$p_{\hat\vartheta}\sim p_\vartheta/r_{\rm obs}$ 及 $p_\vartheta^2/E^2=\Theta(\iota)$，得到长度坐标 (39.1)。重排后 $\xi=-\alpha\sin\iota$，且
$$
 (\xi-a)^2+\eta
   =\beta^2+\xi^2/\sin^2\iota-2a\xi+a^2\sin^2\iota
   =(\alpha+a\sin\iota)^2+\beta^2 .
$$

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

写 $B=\xi^2+\eta$。双根要求 $r^4=(r^2-2Mr)B$ 和 $4r^3=(2r-2M)B$，正根在视界之外，约去 $r$ 后两式给 $r=3M,B=27M^2$。在 $a=0$ 时 (39.1) 给 $\alpha^2+\beta^2=B$；因此用无穷远坐标 $r_{\rm obs}$ 的领先角半径为 $3\sqrt3 M/r_{\rm obs}$，不是 $2M/r_{\rm obs}$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

对固定 $a$，每个允许的同一 $(\xi,\eta)$ 有两种 $\beta$ 符号，故关于横轴（$\beta=0$）对称。改取 $a\mapsto-a$，保持方位坐标不反转，在 (38.3) 中 $\xi\mapsto-\xi$、$\eta$ 不变，视界及允许的 $r_0$ 集合也不变。由 (39.1) 得 $\alpha\mapsto-\alpha$ 而 $\beta^2$ 不变，表现为左右镜像。实际发光物质未必随追迹曲线具有这两种对称。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

写
$$
 B(r,a)=4r^2\left[1-\frac{M^2-a^2}{(r-M)^2}\right].
$$
在 $r=3M,a=0$，值为 $27M^2$，$\partial_aB=0$；$\partial_r$ 的两项是 $8r(1-M^2/(r-M)^2)=18M$ 和 $8r^2 M^2/(r-M)^3=9M$，和为 $27M$。而 $r-3M=-(2a/(9M))\xi+O(a^2/M)$，故 $B=27M^2-6a\xi+O(a^2)$。代屏面关系，$\alpha^2+\beta^2=B+2a\xi-a^2\sin^2\iota=27M^2+4a\alpha\sin\iota+O(a^2)$，配方可见中心在一阶横移到坐标 $2a\sin\iota$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$r_0=3M$ 时 (38.3) 给 $\xi=-2a$、$\eta=27M^2$，代入 $\sin\iota=1,\cos\iota=0$ 得
$$
              (\alpha,\beta)=(2a,\ \pm3\sqrt3 M).
$$
由于 $r_0>r_+$，径向确有定义中的外部双根，(38.5) 说明其非退化；观察角度的 $\Theta(\pi/2)=\eta>0$，两种极向方向都允许。因此这两个点都属于临界曲线；这本身未断言它们是任意倾角下影缘的最大、最小纵坐标。

</div>

## 第四十章

[返回第四十章](40_near_extremal_kerr_equatorial_shadow_and_vertical_segment.md#习题)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

(38.4) 的分母 $r_0-M$ 等于 $Mu$，$\Delta(r_0)=M^2(u^2-\epsilon^2)$，故
$$
 \frac{A}{M^2}=\frac{2(1+u)(u^2-\epsilon^2)}{u},
 \qquad B_*=\frac{4(1+u)^2(u^2-\epsilon^2)}{u^2}.
$$
第一式从 $(1+u)^2+a_*^2$ 中减掉，得到 $a_*X=2-u^2+\epsilon^2+2\epsilon^2/u$。在 $u$ 固定时两种逆幂项都消失；若 $u=\epsilon R$，$\epsilon^2/u^2=R^{-2}$ 不消失，不能沿用固定半径的余项估计。虽 $\epsilon^2/u=\epsilon/R$ 仍趋零，它是横坐标的第一阶位置校正。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

写 $u_{\min}=\epsilon v$，方程变成 $3v^2-\epsilon v^3=4$。在 $\epsilon=0$ 正根 $v_0=2/\sqrt3$，对 $v$ 的导数 $6v_0$ 不为零，故可用隐函数定理。令 $v=v_0+v_1\epsilon+O(\epsilon^2)$，一次系数给 $6v_0v_1-v_0^3=0$，所以
$$
 u_{\min}=\frac2{\sqrt3}\epsilon+\frac29\epsilon^2+O(\epsilon^3).
$$
这根在小 $\epsilon$ 时是靠近视界的第一个零点，因为 (40.5) 的左端在 $0<u<2$ 严格递增。它比视界高出 $M(2/\sqrt3-1)\epsilon+O(M\epsilon^2)>0$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

若取 $u=u_{\min}$，(40.5) 的角条件取等，$y=0$。若要 $|y|\to1$，取 $R=\sqrt2$，则 $3-4/R^2=1>0$，$u=\epsilon\sqrt2$ 的两符号都最终可见。若要 $|y|\to\sqrt3$，取 $u=\sqrt\epsilon$；此时 $u\to0$ 而 $\epsilon/u\to0$，所以 $H\to3>0$。有限的 $R$ 总留下 $4/R^2>0$ 的扣减，无法直接达到接缝高度。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

固定 $R>2/\sqrt3$，(40.3) 给 $H\to3-4/R^2$，(40.7) 给 $\widetilde{\mathcal R}''\to8/R^2$。改取 $u=\sqrt\epsilon$ 时，$\epsilon/u=\sqrt\epsilon$，两式分别给 $H\to3$ 和 $\widetilde{\mathcal R}''\to0$。这条路径径向坐标同样趋向视界，但相对尺度 $u/\epsilon$ 趋于无穷：极限只保留纵坐标线段的端点，而不是有限比例所给的内部。两种近视界路径不产生同一个屏幕位置，也不能用同一个无量纲径向二阶导极限替代。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

上弧 $y^2=3+8u+O(u^2)$，故 $y-\sqrt3=(4/\sqrt3)u+O(u^2)$。这个变换的一阶导数不为零，可平滑反解出 $u=(\sqrt3/4)(y-\sqrt3)+O((y-\sqrt3)^2)$。于是外弧侧 $x+2=\tfrac3{16}(y-\sqrt3)^2+O((y-\sqrt3)^3)$，一、二阶端点导数分别为 $0,3/8$；线段侧 $x=-2$ 则两阶都为零。左右值和一阶导数都接得上，二阶导数发生跳变。

</div>

## 第四十一章

[返回第四十一章](41_kerr_shadow_inclination_threshold_and_critical_layer.md#习题)

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$30^\circ$ 时 $\cos^2\iota=3/4$、$\cot^2\iota=3$，所以 $C=3+3/4-12=-33/4<0$，无近视界线段。$60^\circ$ 时 $\cos^2\iota=1/4$、$\cot^2\iota=1/3$，$C=23/12>0$，无量纲线段为
$$
 x=-4/\sqrt3,\qquad
 -\sqrt{23/12}\le y\le\sqrt{23/12}.
$$
$\iota$ 自自旋轴量起，$90^\circ$ 才是在赤道平面内观察。求有量纲的屏幕位置时要把两个坐标都乘回 $M$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$F_\iota'(0)=8$，$F_\iota''=2(6+4q)-12(1+q)u^2$ 在正轴恰从正变负一次。故 $F_\iota'$ 直到该变号位置一直增加，之后严格下降并趋向负无穷，只有一个正零点。$F_\iota$ 因而先升再降，$F_\iota(0)=C<0$，又趋于负无穷，但 $u=\sqrt2$ 时 $X=0$ 且 $y^2=11+8\sqrt2+\cos^2\iota>0$。于是恰有两个正零点，非负区间就是二者之间。对屏幕而言上、下两个平方根在两端 $y=0$ 接合，而非有两段不相连的半径区间。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在临界角，$w_0=2^{-1/3}$，由 (40.1) 对 $u_{\min}/\epsilon^{2/3}\to w_0$ 展开，
$$
 x-x_*(\iota_c)
 \sim \frac{w_0^2-2/w_0}{\sin\iota_c}\epsilon^{4/3}
 =-\frac{3\cdot2^{-2/3}}{\sin\iota_c}\epsilon^{4/3}.
$$
负号表示最内可见点在极限竖线位置的左侧。这个内端点由连续的角向判据从负变到非负决定，正好有 $y^2=0$，故 $y=0$。不能用固定正 $C$ 的比例律来替代该 $\epsilon^{4/3}$ 水平位移。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$C$ 在 $\iota_c$ 附近光滑，展开得 $d=\sigma C'(\iota_c)$，而
$$
 C'(\iota_c)=2\cos\iota_c
       \left(\frac4{\sin^3\iota_c}-\sin\iota_c\right)>0 .
$$
对 $d+8w_0-4/w_0^2=0$ 求隐导数，得 $dw_0/dd=-1/(8+8/w_0^3)<0$。所以 $\sigma$ 增大（朝赤道转），$d$ 增大，最内可见轨道的径向比例 $w_0$ 变小。结论来自角向可达性而不是改变质量或视界位置。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

临界角 $y^2=8u+O(u^2)$，故 $u=y^2/8+O(y^4)$，并由 $x-x_*=u^2/\sin\iota_c$ 得
$$
 x-x_*=\frac{y^4}{64\sin\iota_c}+O(y^6).
$$
若 $C>0$，上接缝满足 $y^2=C+8u+O(u^2)$，等价于 $y-\sqrt C=(4/\sqrt C)u+O(u^2)$。代回得 $x-x_*=\frac{C}{16\sin\iota}(y-\sqrt C)^2+O((y-\sqrt C)^3)$。线段高度降为零后，极端外弧最左端附近由二次关系换成四次关系。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1　解。** 令 $r=2M+s$，$s>0$。$x=2M+s+2M\log(s/(2M))$，故 $s\sim 2M e^{(x-2M)/(2M)}$，于是 $f=s/(2M+s)=O(e^{x/(2M)})$，而势括号内趋于 $[\ell(\ell+1)+1]/(4M^2)>0$。左端 $V_\ell$ 指数衰减。右端 $x/r\to1$、$f\to1$，对于 $\ell\ge1$，$V_\ell\sim\ell(\ell+1)x^{-2}$；对 $\ell=0$ 则 $V_0\sim2M x^{-3}$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2　解。** $r^2 f\partial_r(u/r)=f(r u_r-u)$，再求导出现 $f'r u_r-f'u+fru_{rr}$。在乘上 $rf$ 后，$-f'u$ 贡献 $-ff'u/r$，移到正势中为 $ff'/r=f\,2M/r^3$。其余的 $f^2u_{rr}+ff'u_r$ 正是 $u_{xx}$，球谐本征值才给 $f\ell(\ell+1)/r^2$。若 $f=1$，$f'=0$，这个额外项不在，只剩平坦空间的角动量势。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3　解。** $\ell=0$ 时 $V_0=2M(r-2M)/r^4$，其导数为 $2M(8M-3r)/r^5$，从正变负处 $r=8M/3$ 是极大。对 $L$ 大，令 $r_{\rm peak}=3M+\epsilon$。驻值要求 $0=L^2[U_{rr}(3M)\epsilon+O(\epsilon^2)]+W_r(3M)+O(\epsilon)$。其中 $U_{rr}(3M)=-2/(81M^4)$、$W_r(3M)=-2/(243M^3)$，后者的 $-U_r/4$ 项在该点为零。由非退化驻点的隐函数得到
$$
 r_{\rm peak}=3M-\frac{M}{3L^2}+O(M L^{-4}).
$$
此处二阶导数仍为负，故是势顶的小位移，而不是光子球自己的半径变动。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4　解。** 右端的相反传播项分别给 $-\omega$ 与 $\omega|R|^2$，交叉项加在一起只贡献实部、不进入 $J$。左端单支给 $-\omega|T|^2$。令两端 $J$ 相等、除以 $\omega>0$，得 $|R|^2+|T|^2=1$。无入射时右端的 $-\omega$ 不在，右出的正流和左出的负流就无法靠一个入射源平衡。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5　解。** 以 $\lambda_{\rm aff}$ 为仿射参数，$E=f\,dt/d\lambda_{\rm aff}$、$J_z=r^2 d\phi/d\lambda_{\rm aff}$。零线元给 $(dr/d\lambda_{\rm aff})^2=E^2-fJ_z^2/r^2$。又 $dx/dr=f^{-1}$，故 $dx/dt=(dr/d\lambda_{\rm aff})/E$；同理 $d\phi/dt=fJ_z/(E r^2)$。写 $b=J_z/E$ 即得所需式，$b_c=1/\sqrt{U(3M)}=3\sqrt3 M$。在圆轨道本身 $dt/d\lambda_{\rm aff}=E/f(3M)$，故用仿射参数量的线性速率还要乘这一换算因子；更改仿射参数的归一化也会改其数值。正文的两种速率都相对于同一外部坐标时间。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1　解。** 对 $u$ 求对数导数得 $u_x/u=i\omega\tanh(\alpha x)$，于是 $u_{xx}/u=i\alpha\omega\operatorname{sech}^2(\alpha x)-\omega^2\tanh^2(\alpha x)$。代入 (43.3)，剩下 $[\omega^2+i\alpha\omega-V_{\rm p}]\operatorname{sech}^2(\alpha x)=0$，故 $\omega=-i\alpha/2\pm\sqrt{V_{\rm p}-\alpha^2/4}$。又 $\operatorname{sech}(\alpha x)\sim 2e^{-\alpha|x|}$，$u$ 在两端分别与 $e^{-i\omega x}$、$e^{i\omega x}$ 成正比，是恰当的纯出射支。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2　解。** 右端 $1-\eta\sim e^{-2\alpha x}$，且 $\eta^{-iq/2}\to1$，所以公共因子是 $e^{i\omega x}$。$F$ 的零次项保留这个指数；带 $(1-\eta)^{iq}$ 的一项又乘上 $e^{-2i\omega x}$，结果为 $e^{-i\omega x}$，即右入射。若指数差成了整数，原来的两个 Frobenius 幂支不再按同一非退化公式分开，Gamma 公式出现极点或对数项也须另作延拓处理；因此不能凭「分母有极点」就判定这一类频率。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3　解。** 匹配给 $\alpha=\sqrt{-U_{xx}(x_c)/(2U(x_c))}=1/(3\sqrt3 M)$，且 $V_{\rm p}=L^2/(27M^2)$。在 $\ell\ge1$ 的这一参数范围，替代模型的正实部根是
$$
 \omega_{n,+}=\frac{\sqrt{L^2-1/4}-i(n+1/2)}{3\sqrt3 M}.
$$
这整个式子只对替代势垒精确。固定 $n$、$L$ 很大时，它的实部 $L/(3\sqrt3 M)+O(L^{-1}/M)$ 和虚部首项 $-(n+1/2)/(3\sqrt3 M)$ 是与原势势顶近似比较的两项；更高阶不能仅靠顶点匹配获得。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4　解。** $y=e^{i\pi/4}s$ 使 $\partial_y^2=-i\partial_s^2$、$y^2=i s^2$，故 $-\partial_y^2-a^2 y^2=-i(-\partial_s^2+a^2s^2)$。Hermite 谐振子的本征值是 $(2n+1)a$，所以 $z_n=-i(2n+1)a$，平方根的正实部支随之给 $\Im\omega<0$，符合时间衰减。若错把 $e^{-ia y^2/2}$ 当作出射，它在实 $y$ 上的相位导数实际朝向两边的内侧；使它转成衰减 Gaussian 需改用 $y=e^{-i\pi/4}s$，此时整体因子是 $+i$。所得增长号对应相反的边界支，而不是同一物理问题变得不稳定。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5　解。** 写 $\omega=\omega_R-i\kappa$、$\kappa=\alpha(n+1/2)>0$。则右支的模长 $|e^{i\omega x}|=e^{\kappa x}$，左支的模长 $|e^{-i\omega x}|=e^{-\kappa x}$，均向自己的无穷端增长，故径向函数不是平方可积驻波。若 $u$ 解实势方程，$\overline u$ 解平方频率 $\overline\omega^2=(-\overline\omega)^2$；共轭右端指数为 $e^{i(-\overline\omega)x}$，左端为 $e^{-i(-\overline\omega)x}$，仍是新频率的出射支。故 $\omega$ 与 $-\overline\omega$ 成对，实部相反、衰减率相同。

</div>

## 第四十四章

[返回第四十四章](44_plane_wave_brinkmann_rosen_and_vacuum_focusing.md#习题)

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$g^{ij}=\delta^{ij}$ 且 $g_{uu}=K=x^THx$ 是唯一随横向坐标变的度规分量，故 $\Gamma^i_{uu}=-\partial_i K/2=-(Hx)_i$。取曲率分量 $R^i{}_{u j u}$，仅 $\partial_j\Gamma^i_{uu}$ 留下，值是 $-H_{ij}$。利用横向度规和曲率的成对对称性得 $R_{uiuj}=-H_{ij}$；对横向指标求和得 $\operatorname{Ric}_{uu}=-\operatorname{tr}H$。例如 $H=\operatorname{diag}(d,-d)$、$d>0$ 时是真空且非平直，沿 $x_1$ 方向 $x_1''=d x_1$，沿 $x_2$ 方向则相对加速度与位移反号。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

对 $-2v'+|x'|^2+K=\chi$ 求导，
$$
 2v''=2x'^Tx''+\partial_u K+(\partial_x K)^Tx'
      =4x'^THx+\partial_u K .
$$
另一方面 $v$ 测地线方程是 $v''+\Gamma^v_{uu}+2\sum_i\Gamma^v_{ui}x_i'=0$，右侧移项并用 (44.2) 也得到 $v''=\tfrac12\partial_u K+2x'^T Hx$。在 $\chi$ 没有随时间变的前提下，只需先解横向，再用一次积分补出 $v$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

设 $M=E^TE'$，$S=(M+M^T)/2$。由 $x=Ey$，横向微分平方的混合项为 $2\,dy^T M y\,du$，而 $v=w+y^T M y/2$ 的混合项为 $-2\,dy^T S y\,du$，因为二次型只看得到对称部分。合计是 $dy^T(M-M^T)y\,du$，它对所有 $y,dy$ 为零当且仅当 $M=M^T$。$E(0)$ 可逆时可选择任意 $E'(0)=B_0E(0)$，其中 $B_0$ 对称，这就使 $E(0)^TE'(0)$ 对称；随后 Wronskian 守恒让条件一直成立。例如 $E(0)=I$ 时任一实对称的非零初始收缩率都可用。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

由两条常系数方程，
$$
 E=\operatorname{diag}(\cosh\omega u,\cos\omega u),\quad
 G=\operatorname{diag}(\cosh^2\omega u,\cos^2\omega u),
 \quad
 \theta=\omega\tanh(\omega u)-\omega\tan(\omega u).
$$
第一次焦点在 $u=\pi/(2\omega)$：$\det E$ 和 $\det G$ 同时成为零，$\theta$ 从左侧趋于负无穷。但原 Brinkmann 的 $K=\omega^2(x_1^2-x_2^2)$ 没有奇点，四维度规仍有行列式 $-1$，曲率分量也有限。这里在变换中丢失的是落体标签的可逆性。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

对于恒定 $H$，$E=I+\tfrac12 H u^2+\tfrac1{24}H^2u^4+O(u^6)$。因此
$B=E'E^{-1}=Hu-\tfrac13 H^2u^3+O(u^5)$。取迹后一次项为零，留下
$$
 \theta=-\tfrac13\operatorname{tr}(H^2)u^3+O(u^5),\qquad
 \det E=1-\tfrac1{12}\operatorname{tr}(H^2)u^4+O(u^6),
$$
第二式来自对 $\theta=(\log\det E)'$ 积分后取指数（起点行列式为一）。$H$ 的本征值虽相反，平方却同号；$H\ne0$ 时二次迹严格正，所以面积在这一阶变小。

</div>

## 第四十五章

[返回第四十五章](45_sandwich_gravitational_wave_symplectic_velocity_memory.md#习题)

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

将 $M^TJM$ 按块相乘，左上角为 $A^TC-C^TA$，右上角为 $A^TD-C^TB$，右下角为 $B^TD-D^TB$。与 $J$ 比较即得三式。第一式左右分别乘 $A^{-T}$ 和 $A^{-1}$，得到 $C A^{-1}=A^{-T}C^T$，所以它是对称的。即使 $A$ 奇异，$M^TJM=J$ 也蕴含 $\det M^2=1$，全传递仍可逆；$A$ 只描述零入波速度的一簇轨迹向「位置」投影的行为，不能代表全相空间映射。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

按 (45.3)，初始单位向量 $e_1$ 对应出波速度 $\omega\sinh(\pi/4)e_1$，$e_2$ 对应 $-\omega e_2/\sqrt2$。对后者，出波位置是 $e_2/\sqrt2$，故后区在 $u-T=1/\omega$ 消成零。第一方向为 $\cosh(\pi/4)+\omega(u-T)\sinh(\pi/4)$，从出波开始严格为正且递增，在后区永远不消成零。$u=T+1/\omega$ 的测地线束第一次在第二方向会聚，并不要求两轴同时为零。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

因 $\chi$ 在两端附近为零，$Q=\chi\operatorname{diag}(1,-1)$。故
$$
 A=I+\varepsilon\operatorname{diag}(1,-1)\int_0^T\chi\,du+O(\varepsilon^2),
 \qquad
 C=-\varepsilon^2 \left(\int_0^T\chi^2\,du\right)I+O(\varepsilon^3).
$$
若 $\int\chi=0$，位移的一阶系数也消失；但只要 $\chi$ 不恒为零，速度的二阶系数仍严格为负的标量倍数。一阶零面积的条件不会消掉平方积分。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

两个独立的无迹矩阵基取 $Z=\operatorname{diag}(1,-1)$、$X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，有 $[Z,X]\ne0$。因 $K(u)=a'(u)Z+b'(u)X$，
$$
 [K(u),K(s)]=[a'(u)b'(s)-b'(u)a'(s)]\,[Z,X].
$$
若导数向量在两个时刻不共线，该对不交换，例如 $a,b$ 是支撑不相交且各自非零的光滑凸起。可是二阶系数只用 $Q(u)^2=(a(u)^2+b(u)^2)I$ 的积分，本来就不需要把不同时刻的矩阵交换。只要两个函数不都恒为零，$c_2>0$，相位差不能使它消失。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

由零积分条件 $C=-c_2\varepsilon^2 I+O(\varepsilon^3)$ 且 $A=I+O(\varepsilon)$，故对称矩阵 $C A^{-1}$ 的两个特征值都满足 $\lambda_j=-c_2\varepsilon^2+O(\varepsilon^3)$。这里 $c_2>0$，所以在小非零 $\varepsilon$ 下两者均负。解 $\det[I+(u-T)C A^{-1}]=0$ 得 $u_j-T=-1/\lambda_j=(c_2\varepsilon^2)^{-1}(1+O(|\varepsilon|))$。将 $\varepsilon$ 取负不改变这个首项；本征方向和高阶误差可能变。如果去掉零平均条件，$C A^{-1}=\varepsilon\int K+O(\varepsilon^2)$，非零实无迹对称首项的两个特征值符号相反。此时后区一般只有负特征值给正的焦距，正特征值对应继续分开，不再有两个后区焦点。

</div>
<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1　解。** 令 $a=HU$，则 $t=H^{-1}\log(HU)$，$\mathbf x=(X_1,X_2,X_3)/(HU)$。约束为 $-UV+X_1^2+X_2^2+X_3^2=H^{-2}$，所以 $V=(a^2|\mathbf x|^2-H^{-2})/U=Ha|\mathbf x|^2-1/(Ha)$。由 $X_0=(U+V)/2$、$X_4=(U-V)/2$ 可复原 (46.4)。当 $U<0$ 时 $HU$ 为负，不能由指数尺度 $e^{Ht}$ 给出，故不是这张图中的点。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2　解。** 非平凡零轨道满足 $dt/ds=|\mathbf P|/a$；在 $a(t_0)=1$ 取它为一，得 $|\mathbf P|=1$。过去仿射长度就是 $H^{-1}$。共动四速度为 $\partial_t$，光线切向量按题设的仿射规范，其所测频率是 $-g(\partial_t,\dot X)=dt/ds=1/a$，在 $a\downarrow0$ 时增长。这个频率是光线相对于特定观测者的量，不能代替曲率不变量；此处的 $R$ 和 Riemann 张量平方分别恒等于 $12H^2$ 和 $24H^4$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3　解。** 记 $a_0=a(t_0)$、$p=|\mathbf P|>0$，时长为 $H^{-1}\operatorname{arsinh}(a_0/p)$。小 $p$ 时 $\operatorname{arsinh}y=\log(2y)+O(y^{-2})$（$y\to\infty$），时长为 $H^{-1}\log(2a_0/p)+O((p/a_0)^2/H)$，趋无穷；大 $p$ 时 $\operatorname{arsinh}y=y+O(y^3)$，所以时长首项 $a_0/(Hp)$。对任何固定非零 $p$，无论多小，过去长度仍有限；只有恰 $p=0$ 才在平直片内有无限过去固有时。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4　解。** 环境内积给 $\langle X_I,X_I\rangle=1$、$\langle V_I,V_I\rangle=-1+1=0$、$\langle X_I,V_I\rangle=0$。因此 $X(s)=X_I+sV_I=(s,s,0,0,1)$ 处处满足约束，且环境二阶导数为零，由 (46.3) 是零测地线。此时 $U=s+1$，在 $s=-1$ 越过平直图边界；$s<-1$ 时已在图外但轨道仍为无障碍的直线，全实数 $s$ 都有定义。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5　解。** $g_{tt}=-1$、$g_{ij}=a^2\delta_{ij}$，其非零联络为 $\Gamma^t_{ij}=a\dot a\,\delta_{ij}$、$\Gamma^i_{tj}=\Gamma^i_{jt}=(\dot a/a)\delta^i_j$。Ricci 时间分量为 $R_{tt}=-3\partial_t(\dot a/a)-3(\dot a/a)^2=-3\ddot a/a$；空间分量的导数项为 $\partial_t(a\dot a)\delta_{ij}$，两类联络乘积合起来加 $\dot a^2\delta_{ij}$，故 $R_{ij}=(a\ddot a+2\dot a^2)\delta_{ij}$，交叉分量为零。代 $a=e^{Ht}$ 得 $R_{tt}=-3H^2$、$R_{ij}=3H^2a^2\delta_{ij}$，即 $R_{ab}=3H^2g_{ab}$ 和 $R=12H^2$。

</div>

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1　解。** 由 (47.1)，给定 $\eta_e<\eta_o$ 的信号最多能跨 $\eta_o-\eta_e$ 的空间角距，两时刻在开区间内，故此差小于 $\pi$。沿最短大圆的零轨道恰到这个角距。让发射时刻趋向 $\eta_e=-\pi/2$，角距上确界为 $\eta_o+\pi/2$（不是在端点真的发出信号）。而同一 $\eta_o$ 的未来事件视界角度为 $\pi/2-\eta_o$，二者之和为 $\pi$，仅在 $\eta_o=0$ 两角相等。前者描述过去可见性，后者描述事件能否在未来到达。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2　解。** 距离为 $d_h=H^{-1}(\pi/2-\eta)/\cos\eta$。在 $\eta=0$ 为 $\pi/(2H)$。令 $\delta=\pi/2-\eta\downarrow0$，则 $\cos\eta=\sin\delta\sim\delta$，故未来极限 $H^{-1}$；当 $\eta\to-\pi/2$，分子趋 $\pi$ 而分母趋零，所以距离趋正无穷。不过每个有限切片内的面积半径都是 $H^{-1}\sec\eta\sin(\pi/2-\eta)=H^{-1}$，两端取极限也同样。不能只从面积半径直接读长路径的空间距离。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3　解。** 在 $X_4>|X_0|$，$r=\sqrt{X_1^2+X_2^2+X_3^2}$，$t_s=H^{-1}\operatorname{artanh}(X_0/X_4)$。静态域在全局切片的角距上限是 $\pi/2-|\eta|$，依次取 $\pi/4,\pi/2,\pi/4$。当 $\eta=-\pi/4$ 时，小的上限是过去事件视界 $\pi/2+\eta$；在 $\eta=0$ 两界重合；当 $\eta=\pi/4$ 时，小的上限由未来事件视界 $\pi/2-\eta$ 决定。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4　解。** 由守恒式 $f\,dt_s/d\lambda=E$ 和径向零条件得 $dr/d\lambda=E$。仿射增量为 $(r-r_0)/E$，而 $dt_s/dr=1/f$，所以静态时间增量是 $H^{-1}[\operatorname{artanh}(Hr)-\operatorname{artanh}(Hr_0)]$。当 $r\to H^{-1}$，前者趋有限的 $(H^{-1}-r_0)/E$，后者发散。静态图无限的坐标距离并不代表轨道在那里遭遇曲率奇点；全局超曲面已给出其延伸。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5　解。** 由度量，$\Gamma^r_{t_s t_s}=f f'/2$。静止四速度只含 $u^{t_s}=f^{-1/2}$，故加速度径向分量为 $a^r=f'/2=-H^2r$，指向内，大小 $\sqrt{g_{rr}(a^r)^2}=H^2r/\sqrt f$。对光线守恒量 $E=-g(\partial_{t_s},k)$，静止观测者测频 $\omega(r)=-g(u,k)=E/\sqrt f$，中心 $f(0)=1$ 给 $\omega(0)=E$；所以中心收频与当地发频之比为 $\sqrt{f(r)}$。当 $r\uparrow H^{-1}$，维持静止的加速度发散，而固定当地发频所对应的中心收频趋零，两者反映的是静态观测者族，不表示曲率在该处发散。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

由 $l'/l=\theta/3$，
$$
 \frac{l''}{l}=\frac{\theta'}3+\frac{\theta^2}9
 =-\frac{\|S\|_{\mathrm F}^2+\operatorname{Ric}(U,U)}3
$$
其中使用无转动条件 $\Omega=0$。若 Ricci 收敛条件成立，则 $l''\le0$，因 $l>0$。于是当 $l'(\tau_0)<0$ 时，凹函数切线估计给
$$
 l(\tau)\le l(\tau_0)+l'(\tau_0)(\tau-\tau_0).
$$
其右侧在 $\tau-\tau_0=l(\tau_0)/|l'(\tau_0)|=3/|\theta_0|$ 时等于零。若参考线和 Jacobi 方程在此之前光滑延伸，$l$ 就不可能始终为正，必发生聚焦。这个证明把膨胀率估计转化为直接的体积半径凹性。它不需要在焦点处继续定义 $B=A'A^{-1}$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$\mathcal R=0$ 给 $A''=0$，所以 $A(\tau)=\operatorname{diag}(1-a_1\tau,1-a_2\tau,1-a_3\tau)$。最先有一项变零的时刻为
$$
 \tau_*=\frac1{\max_i a_i}.
$$
初始形变矩阵是 $B(0)=-\operatorname{diag}(a_1,a_2,a_3)$，其转动部分为零，初始膨胀率 $\theta_0=-(a_1+a_2+a_3)$。一般上界为 $3/(a_1+a_2+a_3)$，因为 $\max_i a_i\ge(a_1+a_2+a_3)/3$，确有 $\tau_*\le3/|\theta_0|$。等号成立当且仅当所有 $a_i$ 相同，也就是初始剪切为零的各向同性情况。更强的方向性压缩会提前产生一个退化方向。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

由 $\mathcal R=0$，$A(\tau)=I+\tau\Omega_0$，具体为
$$
 A(\tau)=\begin{pmatrix}1&-a\tau&0\\a\tau&1&0\\0&0&1\end{pmatrix}.
$$
行列式 $1+a^2\tau^2>0$，体积 $V=1+a^2\tau^2$，膨胀率
$$
 \theta(\tau)=V'/V=\frac{2a^2\tau}{1+a^2\tau^2}.
$$
所有有限 $\tau$ 都没有焦点。初始 $\theta(0)=0,S(0)=0$，但 $\|\Omega(0)\|_{\mathrm F}^2=2a^2>0$，由 (48.3) 得 $\theta'(0)=2a^2$，与显式解相符。因初始无转动假设及负膨胀假设不成立，不能对它使用定理 48.4。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

矩阵方程为 $A''+\kappa^2 A=0$，且初值为各向同性，故
$$
 A(\tau)=\left(\cos(\kappa\tau)-\frac a\kappa\sin(\kappa\tau)\right)I.
$$
首个正焦时刻满足 $\tan(\kappa\tau)=\kappa/a$，且位于 $(0,\pi/(2\kappa))$，故 $\tau_*=\arctan(\kappa/a)/\kappa$。正数 $y$ 满足 $\arctan y<y$（对其导数与 $1$ 比较后积分），于是 $\tau_*<1/a$。初始膨胀率为 $-3a$，一般界恰为 $1/a$；这里严格较早聚焦，符合正的各向同性潮汐矩阵带来的 $\operatorname{Ric}(U,U)=3\kappa^2>0$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

对任意固定 $\mathbf a$，例 48.5 的四速度恒为 $(\sqrt{1+c_0^2|\mathbf a|^2},-c_0\mathbf a)$。它的 Minkowski 范数平方为 $-(1+c_0^2|\mathbf a|^2)+c_0^2|\mathbf a|^2=-1$，四加速度为零，故在全部 $\tau\in\mathbb R$ 都是光滑单位类时测地线。在 $\mathbf a=0$ 对初始标记求导，Jacobi 矩阵是 $(1-c_0\tau)I$，在 $\tau=1/c_0$ 变成零矩阵。失效的是从邻近初始标签到参考线正交空间位移的微分映射，而不是任一固定 $\mathbf a$ 的测地线轨迹。不同标签对应的事件固有时坐标未必相同时间，但在参考线上正交变分的三维秩已消失，正是本章指定的焦点定义。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

$\dot a/a=p/t$，$\ddot a/a=p(p-1)/t^2$。根据 (49.2)，
$$
 \theta=3p/t,\qquad \operatorname{Ric}(U,U)=3p(1-p)/t^2\ge0
$$
（$0<p\le1$）。在 $t_0$ 处的 $H_0=p/t_0$，所以过去正尺度区间 $(0,t_0]$ 的实际固有时长度是 $t_0$，而定理 49.2 的上界为 $t_0/p$，确实 $t_0\le t_0/p$。当 $p=1$ 时恰取等；若 $0<p<1$，因严格减速作用而更早遇到 $a=0$ 的坐标边界。这个比较单独不能判定端点是否为曲率奇点。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

以 (49.5) 计算。对 $p=2/3$，有 $p^2(p-1)^2+p^4=4/81+16/81=20/81$，所以
$$
 K=\frac{80}{27t^4}.
$$
对 $p=1/2$，对应两项都是 $1/16$，故 $K=3/(2t^4)$。两个曲率缩并均在 $t\downarrow0$ 发散。它们是坐标不变量，不能通过形式上改变某个坐标将其光滑化为一个具有有限曲率的时空事件。因此沿共动世界线在这个有限固有时端点不存在以光滑 Lorentz 度量连接的那种延拓，区别于 Milne 坐标边界。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

由 (49.3)，收敛条件为 $4\pi G\rho(1+3w)-\Lambda\ge0$。若 $\rho>0,w=-1,\Lambda=0$，则 $\rho(1+3w)=-2\rho$，得到 $\operatorname{Ric}(U,U)=-8\pi G\rho<0$，条件不成立。若无物质 $\rho=p=0$ 且 $\Lambda>0$，同样 $\operatorname{Ric}(U,U)=-\Lambda<0$。二者在共动加速度方程中都有 $\ddot a/a>0$，说明正的宇宙学常数或这种负压力源可以违反共动 Ricci 收敛条件。它们并不需要使能量密度本身为负。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

在固定 $\chi_0$ 与单位三维方向 $\mathbf n$ 下，Milne 轨迹的 Minkowski 坐标为
$$
 (T,\mathbf R)=(t\cosh\chi_0,\ t\sinh\chi_0\,\mathbf n).
$$
对 $t$ 求导，Minkowski 范数平方为 $-\cosh^2\chi_0+\sinh^2\chi_0|\mathbf n|^2=-1$，速度是常向量。故四加速度为零，并可将同一个线性式定义在 $t$ 的全部实数上。$t<0$ 时直线进入原未来光锥之外的区域，已经不属于原 Milne 的正尺度坐标片，但它在全局 Minkowski 时空依然是光滑单位类时测地线。此处共动束在原点发生聚焦，然而原点处时空平直，不是几何曲率奇点。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

$a=e^{Ht}$ 给 $\dot a/a=H$、$\ddot a/a=H^2$。因此
$$
 \theta=3H,\qquad \operatorname{Ric}(U,U)=-3H^2,\qquad K=12(H^4+H^4)=24H^4 .
$$
最后用了 $k=0$。过去指向的共动束初始膨胀率虽变成 $-3H<0$，但沿其切向的 Ricci 二次型仍为 $-3H^2<0$，因此定理 48.4 的收敛条件不满足。定理 49.2 也要求过去区间中 $\ddot a\le0$，这里实际上 $\ddot a>0$。共动线的固有时为 $t$，可以在这个正尺度坐标片向过去趋于 $-\infty$，故不违背任何一条有条件的聚焦定理。至于该时空片的非共动测地线是否有有限过去长度，应单独分析，如第 46 章所做，不能从共动时间范围直接判定。

</div>

## 第50章　共形缩放保持光锥，为什么却会改变仿射参数和曲率

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

若 $u=u_0$ 常数，所有一阶、二阶导数为零，所以两 Levi–Civita 联络相同，Ricci 张量（两个协变指标）也相同。标量曲率 $\operatorname{Scal}_{\tilde g}=e^{-2u_0}\operatorname{Scal}_g$，因为缩并使用了逆度量。类时固有时间隔满足 $d\tilde\tau=e^{u_0}d\tau$，长度放大同一正比例因子。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

由 (50.3)，新仿射长度为
$$
 \int_1^L(1+\lambda)^{-2}d\lambda
 =\frac12-\frac1{1+L}.
$$
当 $L\to\infty$ 时趋于有限值 $1/2$。这说明沿这一轨迹原仿射参数的无限长度可以在共形缩放后成为有限长度；是否还能在更大时空中继续延拓，要另行考察流形与度量的边界。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

$d=2$ 时
$\widetilde{\operatorname{Ric}}_{ij}=\operatorname{Ric}_{ij}-g_{ij}\Box_g u$，
$\operatorname{Scal}_{\tilde g}=e^{-2u}(\operatorname{Scal}_g-2\Box_g u)$。若 $g$ 平直且 $\Box_gu=0$，右侧为零。二维中 Riemann 曲率张量由标量曲率及度量的代数对称形式决定，故零标量曲率给 Riemann 张量也为零，从而新度量局部平直。该最后一步利用了二维特殊性，不能直接推广到高维。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

$\partial_\eta u=\kappa$，空间导数零，Hessian 全零，$\Box_{g_0}u=0$，$|du|_{g_0}^2=-\kappa^2$。由 (50.4) 第一式，
$\widetilde{\operatorname{Ric}}_{00}=2\kappa^2-2\kappa^2=0$，
$\widetilde{\operatorname{Ric}}_{ii}=2\kappa^2$（不求和），非对角为零。用 $\tilde g^{ii}=e^{-2u}g_0^{ii}$ 缩并得到标量曲率 $6\kappa^2e^{-2\kappa\eta}$，与第二式
$e^{-2u}[0-0-6(-\kappa^2)]$ 相同。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

$a''=p(p-1)\eta^{p-2}$，例题 50.4 给 $\operatorname{Scal}_{\tilde g}=6p(p-1)\eta^{-2p-2}$。对平直度量零直线以 $\eta$ 为仿射参数，(50.3) 给新仿射长度 $\int_{\eta_0}^L a(\eta)^2 d\eta=\int_{\eta_0}^L \eta^{2p}d\eta$（$\eta_0>0$）。当 $2p\ge-1$ 时积分发散，包括等号的对数发散；当 $p<-1/2$ 时积分收敛。结论仅关于朝该参数端点的仿射长度。

</div>

## 第51章　标量二阶算子在共形缩放下为何要连同曲率项一起改变

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$d=2$ 时 $p=c_d=0$，所以 $L_g=\Box_g$，(51.1) 给 $\Box_{\tilde g}f=e^{-2u}\Box_g f$，恰为 (51.2) 右侧权重 $e^{-(0+2)u}$。上一章的二维曲率变换因曲率系数为零，在此不影响算子。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

当 $u=u_0$ 常数，$\Box_{\tilde g}=e^{-2u_0}\Box_g$、$\operatorname{Scal}_{\tilde g}=e^{-2u_0}\operatorname{Scal}_g$，所以普通 $f$ 满足 $L_{\tilde g}f=e^{-2u_0}L_g f$。若再乘常数权重 $e^{-pu_0}$，则线性性给两边共同因子 $e^{-(p+2)u_0}$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

$d=3$ 得 $p=1/2,c_d=1/8$，故 $2c_d(d-1)=1/2=p$，$c_d(d-1)(d-2)=1/4=p^2$。$d=6$ 得 $p=2,c_d=1/5$，故 $2c_d(d-1)=2=p$，$c_d(d-1)(d-2)=4=p^2$。在两个维数中，一阶项同样因 $2p=d-2$ 抵消，两个零阶缩放附加项的系数也与曲率项严格相抵。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$a''/a=2/\eta^2$，故 $\xi=0$ 时零阶系数为 $-2/\eta^2$，$\xi=1/6$ 时为零。空间常量模式使 $\Delta_{\mathbf x}\chi=0$。最小耦合给 $\chi''-2\chi/\eta^2=0$，代入 $\eta^\alpha$ 得 $\alpha(\alpha-1)-2=0$，根 $2,-1$，故通解 $A\eta^2+B\eta^{-1}$。共形耦合给 $\chi''=0$，通解 $C+D\eta$（$\eta>0$）。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

定义 $\phi=\chi/a$，由 $d=4$ 的 (51.2)，
$(\Box_{\tilde g}-\operatorname{Scal}_{\tilde g}/6)(\chi/a)=a^{-3}\Box_{g_0}\chi=0$，正是此时的 (51.4)。若 $\chi=1$，则 $\phi=a^{-1}$。在 (51.3) 中直接代入 $\phi'= -a'/a^2$、$\phi''=-a''/a^2+2(a')^2/a^3$，一阶耦合项抵消平方导数，得到 $\Box_{\tilde g}\phi=a''/a^4$；而 $\operatorname{Scal}_{\tilde g}\phi/6=(a''/a^3)/a=a''/a^4$，相减为零。

</div>

## 第52章　共形缩放改变了 Ricci 曲率，Riemann 曲率中的哪部分却能够保持

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

四项缩并依次为 $dP_{jl}$、$g_{jl}\operatorname{tr}_gP$、$-P_{jl}$、$-P_{jl}$，总和即 $(d-2)P_{jl}+g_{jl}\operatorname{tr}_gP$。若该式等于 Ricci，再取迹，左侧为 $2(d-1)\operatorname{tr}_gP$，右侧为 $\operatorname{Scal}$，故迹唯一。代回并除 $d-2$（$d\ge3$）即唯一得到 (52.4)。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

$d=4$ 有 $\operatorname{Scal}=4\Lambda$，所以 $P=\frac12(\Lambda g-4\Lambda g/6)=\Lambda g/6$。若 $W=0$，则 $R=g\mathbin{\wedge} P$，由 (52.2) 得 $R_{ijkl}=\frac{\Lambda}{3}(g_{ik}g_{jl}-g_{il}g_{jk})$，正是对应常截面曲率 $\Lambda/3$ 的形式（Einstein 常数按给定常数理解）。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

由 (52.9)，$\tilde W_{ijkl}=e^{2u}W_{ijkl}$、$\tilde W^k{}_{lij}=W^k{}_{lij}$。若提升全部四个指标，每个逆度量乘 $e^{-2u}$，故 $\tilde W^{ijkl}=e^{-6u}W^{ijkl}$。全缩并平方乘 $e^{2u}e^{-6u}=e^{-4u}$。Lorentz 签名下全缩并平方未必非负，这里只讨论缩放权。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

平直度量 Hessian 仅有 $u_{00}=u''$，梯度外积仅有 $(du\otimes du)_{00}=(u')^2$；$|du|^2=-(u')^2$。故 $Q_{00}=-u''+(u')^2-\frac12(u')^2=-u''+(u')^2/2$，$Q_{ij}=(u')^2\delta_{ij}/2$，混合分量零。因平直 $P=0$，由 (52.7) 得 $\tilde P=Q$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

当 $K_2=-K_1$，$P|_1=K_1g_1/2$、$P|_2=K_2g_2/2$。混合的 $g\mathbin{\wedge} P$ 分量由两系数之和零而消失；在每个因子内部，$g\mathbin{\wedge} P$ 恰为各常截面曲率 $K_i$ 的 Riemann 曲率。原图直积曲率仅来自这两个因子，没有其他混合项，所以 $W=0$。然而 $\operatorname{Ric}=K_1g_1-K_1g_2$，只要 $K_1\ne0$ 即非零。

</div>

## 第53章　把 Minkowski 时空的无穷远画到有限圆柱上，它的因果边界是什么

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

由正切和差公式，$\tan V+\tan U=\sin(V+U)/(\cos U\cos V)$，$\tan V-\tan U=\sin(V-U)/(\cos U\cos V)$。因此 $t=\sin T/(2\cos U\cos V)$、$r=\sin R/(2\cos U\cos V)$。再用 $2\cos U\cos V=\cos T+\cos R$ 得 (53.4)。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

固定 $v=v_0$ 等价于 $V=\arctan v_0$ 常数，$u\to-\infty$ 则 $U\to-\pi/2$。边界点满足 $T-R=2U\to-\pi$、$R=V+\pi/2\in(0,\pi)$，故落在 $\mathscr I^-$ 内部。新仿射增量 $\int_{-\infty}^{u_0}\Omega^2du=\frac4{1+v_0^2}\int_{-\infty}^{u_0}(1+u^2)^{-1}du=\frac4{1+v_0^2}(\arctan u_0+\pi/2)$，有限；原参数增量无穷。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

$t=0$ 给 $u=-r,v=r$，所以 $U=-\arctan r,V=\arctan r$，得 $T=0,R=2\arctan r\in[0,\pi)$，随 $r\to\infty$ 单调趋 $\pi$。球面径向度量是 $dR^2+\sin^2R\,d\Omega_2^2$，此切片在共形圆柱中恰是三球面去掉另一极点的域。其共形因子 $2\cos^2(\arctan r)=2/(1+r^2)$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

在 $\mathscr I^-$ 内部，$U\to-\pi/2$、$V$ 有限，紧支撑给 $F(\tan U)$ 最终恒零。故由 (53.7)，边界值为 $-F(\tan V)/\sin R$，其中 $R=V+\pi/2\in(0,\pi)$。符号不同因为原径向规则波 $\chi=F(u)-F(v)$ 由向外项与向内项之差构成，过去无穷远保留下来的恰是第二项。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

圆柱度量的径向体积元正比于 $\sin^2R\,dR$，故径向 Laplace 算子是 $\sin^{-2}R\,\partial_R(\sin^2R\,\partial_R)$，给 $\Box_{\widehat g}f=-f_{TT}+f_{RR}+2\cot R\,f_R$。令 $f=w/\sin R$，$\sin^2R\,f_R=\sin R\,w_R-\cos R\,w$，对 $R$ 再求导得 $\sin R\,w_{RR}+\sin R\,w$。加时间项 $-w_{TT}/\sin R$ 及减去 $f=w/\sin R$，两项 $w$ 抵消，得到所求。

</div>


## 第五十四章习题解答

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

普通斜对称矩阵 $\eta A$ 的六个独立分量中，三个为空间—空间指标对 $(1,2),(1,3),(2,3)$，给空间平面中的转动；三个为 $(0,j)$、$1\le j\le3$，给时间—空间变换。对所给 $X$，逆变坐标 $X^0=x^1,X^1=t$，下降后 $X_0=-x^1,X_1=t$，故 $\partial_tX_1+\partial_{x^1}X_0=1-1=0$；其余对称导数均零。于是 $\mathcal L_X\eta=0$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

对逆变坐标 $(K_b)^i=2(b\cdot x)x^i-x^2b^i$ 取散度，第一项给 $2(b\cdot x)+2d(b\cdot x)$，第二项给 $-2(b\cdot x)$，故总和为 $2d(b\cdot x)$。直接再微分协变分量可得
$$
 \partial_i\partial_j(K_b)_k=
        2(\eta_{jk}b_i+\eta_{ik}b_j-\eta_{ij}b_k).
$$
对应因子 $\sigma=2b\cdot x$ 的梯度为 $2b_i$，故核对 (54.6)。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

原度量下伸缩的因子为一。由 (54.4)，新因子为 $1+x^i\partial_i u$。在 Euclid 去原点域取 $u=-\log|x|$，由 $x\cdot\nabla\log|x|=1$ 得 $1+x\cdot\nabla u=0$，故伸缩场在这一个新度量上确实是 Killing 场。实际也可由径向共同缩放在 $|x|^{-2}\eta$ 中的比例相消看到。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

$b^2=0$ 时，$N_s=1-2s(b\cdot x)$，流为 $(x-sx^2b)/(1-2s(b\cdot x))$。若初始 $x^2=0$，则
$$
 F_s(x)=\frac{x}{1-2s(b\cdot x)}.
$$
只在从 $s=0$ 延拓且分母不为零的区间取作该初值的流；若 $b\cdot x\ne0$，分母会在 $s=[2(b\cdot x)]^{-1}$ 处为零，原平直坐标表达不能穿越该点。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

写 $X=X^u(u,v)\partial_u+X^v(u,v)\partial_v$，双零度量 $g_{uv}=g_{vu}=-1/2$、$g_{uu}=g_{vv}=0$。共形 Killing 方程的 $uu$ 分量给 $-\partial_u X^v=0$，$vv$ 分量给 $-\partial_v X^u=0$。在开矩形内可分别沿固定 $v$ 或固定 $u$ 的线段积分，得 $X^u=f(u),X^v=h(v)$。混合分量给因子 $\sigma=(f'(u)+h'(v))/2$，不再约束两函数，因此这种形式也是充分的。

</div>

## 第五十五章习题解答

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

$k=(1,1,0,0)$，$x\cdot k=-\lambda+\lambda=0$，且 $x^2=-\lambda^2+\lambda^2+1=1$。$b=e_0$ 给 $b\cdot k=-1$。于是伸缩荷为零，二次荷为 $2(b\cdot x)\cdot0-x^2(b\cdot k)=1$，沿线均恒定。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

直接计算 $x(s)\cdot U=x_0\cdot U+sU^2=x_0\cdot U-s$，故导数为 $-1$。伸缩的因子为一，类时单位切向平方为 $-1$，正与 (55.1) 的右侧等于 $-1$ 相符。这不是零测地线的伸缩守恒情形。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

双零度量为 $-du\,dv+r^2d\Omega_2^2$，所以 $g_{uv}=-1/2$。沿 $u=u_0$ 有 $k=\partial_v$，由 (55.5)，$X^u=(1+u_0^2)/2$，故 $E=-g(X,k)=(1+u_0^2)/4$。另一方面 $dT/dv=(1+v^2)^{-1}$，第五十三章给
$$
 \frac{d\widehat\lambda}{dv}=\Omega^2=\frac4{(1+u_0^2)(1+v^2)}.
$$
链式求导给 $dT/d\widehat\lambda=(1+u_0^2)/4$，与荷完全一致。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

常数 $T^{ij}=c\eta^{ij}$ 确实对称且散度零，但其迹为 $cd\ne0$。对 $X=x$，$J^i=c\eta^{ij}x_j=cx^i$，故 $\partial_i J^i=cd$。伸缩因子一，(55.7) 右端正是 $cd$。源项不为零，故该例不是无迹情形的散度零流，不能认为其任意闭域总通量为零。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

下降两个指标要乘两份新度量，因此
$$
 \tilde T_{ij}=\tilde g_{ia}\tilde g_{jb}\tilde T^{ab}
      =e^{4u}e^{-(d+2)u}g_{ia}g_{jb}T^{ab}
      =e^{(2-d)u}T_{ij}.
$$
在 $d=4$ 时逆变权重是 $e^{-6u}$，协变权重为 $e^{-2u}$。不能把两者混用，因为每个下降指标自身带有 $e^{2u}$ 的缩放。

</div>
