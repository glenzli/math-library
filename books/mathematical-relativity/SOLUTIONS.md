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
