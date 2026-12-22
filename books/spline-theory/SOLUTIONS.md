# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 这里 $h_0=1$、$h_1=2$，$d_0=1$、$d_1=-1/2$。由定理 1.3，$M_0=M_2=0$，且
$$
6M_1=6\left(-\frac12-1\right)=-9,
$$
所以 $M_1=-3/2$。用命题 1.2 的式 (1.1) 分别还原两段，得到
$$
s(x)=
\begin{cases}
\dfrac54x-\dfrac14x^3,&0\le x\le1,\\[4pt]
1+\dfrac12(x-1)-\dfrac34(x-1)^2+\dfrac18(x-1)^3,&1\le x\le3.
\end{cases}
$$
两段在 $x=1$ 处的斜率都是 $1/2$。由于 $s'(1)>0$，按导数的定义，对充分小的正数 $t$ 有 $s(1+t)>s(1)$。所以虽然 $(1,1)$ 是三个数据点中最高的点，$x=1$ 却不是 $s$ 的局部极大点。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** $g(0)=g(1)=g(2)=0$，所以扰动不改变插值条件。在 $x=1/2$ 处，左段的函数值和一阶导数都为零，与右段相接。因此 $g$ 是 $C^1$ 且分段 $C^2$ 的，$s+\lambda g$ 属于定义 1.6 的比较类。

在左段，$g''(x)=6x-2$，所以 $g''$ 在 $1/2$ 处的左极限为 $1$，右极限为零。由于 $s''$ 在那里连续，$s+\lambda g$ 是 $C^2$ 的当且仅当 $\lambda=0$。由定理 1.7 的式 (1.4) 及反例 1.8 中算出的 $\mathcal E(s)=6$，
$$
\mathcal E(s+\lambda g)
=6+\lambda^2\int_0^{1/2}(6x-2)^2\,\mathrm{d}x
=6+\frac{\lambda^2}{2}.
$$
最后一步可用原函数 $12x^3-12x^2+4x$ 在两端求差。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由命题 1.2 中的二阶导数插值公式，令 $t=(x-x_i)/h_i$，则 $s''(x)=(1-t)M_i+tM_{i+1}$。平方后在 $0\le t\le1$ 上积分，利用 $(1-t)^2$、$2t(1-t)$、$t^2$ 的积分均为 $1/3$，得到
$$
\int_{x_i}^{x_{i+1}}(s'')^2\,\mathrm{d}x
=\frac{h_i}{3}\bigl(M_i^2+M_iM_{i+1}+M_{i+1}^2\bigr).
$$
逐段相加即为第一式。

为得第二式，在每一段记 $s_i=s|_{I_i}$，用分部积分写成
$$
\int_{x_i}^{x_{i+1}}(s_i'')^2\,\mathrm{d}x
=[s_i''s_i']_{x_i}^{x_{i+1}}-s_i'''(y_{i+1}-y_i).
$$
这里 $s_i'''=(M_{i+1}-M_i)/h_i$ 是常数。把各段相加，内节点的边界项由 $s',s''$ 的连续性抵消，两端的边界项由定义 1.1 的自然条件消失，故
$$
\mathcal E(s)
=\sum_{i=0}^{n-1}(M_i-M_{i+1})d_i
=\sum_{i=1}^{n-1}M_i(d_i-d_{i-1}).
$$
最后一步重新按 $M_i$ 合并，并用 $M_0=M_n=0$。当 $n=1$ 时，最后的空和为零，与直线段的积分一致。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 设中间节点的二阶导数为 $M_1$。定理 1.3 证明中，式 (1.3) 来自一阶导数的接合；只要给定两端的二阶导数，这一步并不要求它们为零。取端点二阶导数为 $0,\lambda$，接合方程就是
$$
4M_1+\lambda=-12,\qquad M_1=-3-\frac{\lambda}{4}.
$$
反过来，给定这三个二阶导数，命题 1.2 唯一确定两段。它们在 $1$ 处有相同的函数值和二阶导数，一阶导数也因接合方程相同。故拼成的 $u_\lambda$ 存在且唯一。

令 $w=u_\lambda-s$。它在三个节点处的二阶导数依次是 $0,-\lambda/4,\lambda$，且每段的二阶导数都是仿射函数。练习 1.3 第一式的逐段积分计算不依赖端点条件，故也可用于 $w$。再由定理 1.7 的式 (1.4)，
$$
\begin{aligned}
\mathcal E(u_\lambda)-\mathcal E(s)
&=\mathcal E(w)\\
&=\frac13\left[2\left(-\frac{\lambda}{4}\right)^2
+\left(-\frac{\lambda}{4}\right)\lambda+\lambda^2\right]
=\frac{7\lambda^2}{24}.
\end{aligned}
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 设 $v$ 是 $C^1$ 且分段 $C^2$ 的函数，在所有插值节点取零。则对任意 $\varepsilon\in\mathbb R$，$u+\varepsilon v$ 都属于定义 1.6 的 $\mathcal A$。展开平方得
$$
\mathcal E(u+\varepsilon v)-\mathcal E(u)
=2\varepsilon\int_{x_0}^{x_n}u''v''\,\mathrm{d}x
+\varepsilon^2\mathcal E(v).
$$
左边作为 $\varepsilon$ 的函数在 $0$ 处最小，因此它在 $0$ 处的导数为零，即 $\int_{x_0}^{x_n}u''v''\,\mathrm{d}x=0$。

先在首段 $[x_0,x_1]$ 上取
$$
v_L(x)=\frac{(x-x_0)(x_1-x)^2}{(x_1-x_0)^2},
$$
在其余区间取零。它在首段两端取零，且 $v_L'(x_0)=1$、$v_L'(x_1)=0$，所以与零函数接起来仍是 $C^1$ 的。由于 $u'''$ 在首段为常数，按式 (1.5) 的分部积分计算，含 $u'''v_L$ 的边界项为零，得到
$$
0=\int_{x_0}^{x_n}u''v_L''\,\mathrm{d}x
=[u''v_L']_{x_0}^{x_1}=-u''(x_0).
$$

再在末段 $[x_{n-1},x_n]$ 上取
$$
v_R(x)=\frac{(x-x_n)(x-x_{n-1})^2}{(x_n-x_{n-1})^2},
$$
在其余区间取零。它在末段两端取零，且 $v_R'(x_{n-1})=0$、$v_R'(x_n)=1$，也满足扰动的条件。在末段用同一分部积分公式，得到
$$
0=\int_{x_0}^{x_n}u''v_R''\,\mathrm{d}x
=[u''v_R']_{x_{n-1}}^{x_n}=u''(x_n).
$$
即使 $n=1$，这两个扰动也分别只在所检验的端点有非零斜率，计算仍然成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 在 $[0,2)$ 上，定义 2.1 的零次层只有 $N_{1,0}=1$。它进入 $N_{0,1}$ 的第二项和 $N_{1,1}$ 的第一项。在 $[2,5)$ 上，只有 $N_{2,0}=1$，它进入 $N_{1,1}$ 的第二项和 $N_{2,1}$ 的第一项。所以
$$
\bigl(N_{0,1}(x),N_{1,1}(x),N_{2,1}(x)\bigr)=
\begin{cases}
\bigl((2-x)/2,\ x/2,\ 0\bigr),&0\le x<2,\\
\bigl(0,\ (5-x)/3,\ (x-2)/3\bigr),&2\le x<5.
\end{cases}
$$
在第一段，所求组合为 $2(x/2)=x$。在第二段，包括结点 $x=2$，它等于
$$
\frac{2(5-x)+5(x-2)}{3}=x.
$$
这就验证了整个指定区间上的等式。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 按定义 2.1，在 $[2,4)$ 上只有 $N_{2,0}=1$，因此一次层只留下
$$
N_{1,1}(x)=\frac{4-x}{2},\qquad N_{2,1}(x)=\frac{x-2}{2}.
$$
再代入递推，得到
$$
\begin{aligned}
N_{0,2}(x)&=\frac{4-x}{3}\,\frac{4-x}{2},\\
N_{1,2}(x)&=\frac{x-1}{3}\,\frac{4-x}{2}
             +\frac{7-x}{5}\,\frac{x-2}{2},\\
N_{2,2}(x)&=\frac{x-2}{5}\,\frac{x-2}{2}.
\end{aligned}
$$
代入 $x=2$，得到 $\bigl(\tfrac23,\tfrac13,0\bigr)$；从左趋近 $4$，得到 $\bigl(0,\tfrac35,\tfrac25\bigr)$。

在 $x=4$，零次层换成 $N_{3,0}(4)=1$。一次层中 $N_{2,1}(4)=(7-4)/(7-4)=1$，$N_{3,1}(4)=(4-4)/(7-4)=0$，其余也为零。因此二次层只收到来自 $N_{2,1}(4)$ 的贡献：$N_{1,2}(4)=(7-4)/5=\tfrac35$，$N_{2,2}(4)=(4-2)/5=\tfrac25$。原定义在 $4$ 处的向量等于左极限。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由命题 2.5，零次层从左趋近 $1$ 时只有 $L^-_{2,0}(1)=1$，从右趋近时只有 $L^+_{5,0}(1)=1$。在递推中，低一次的下标 $j$ 只可能贡献给新一层的下标 $j$ 和 $j-1$。把系数中的 $x$ 换成 $1$：

- 左侧到一次层时，下标 $2$ 的极限乘以 $(1-t_2)/(t_3-t_2)=1$ 留在下标 $2$，给下标 $1$ 的系数为 $(t_3-1)/(t_3-t_2)=0$。到二次层时，只需把这两个分式的 $t_3$ 换成 $t_4$；因为 $t_3=t_4=1$，所以仍只有下标 $2$ 的极限为 $1$。
- 右侧到一次层时，下标 $5$ 的极限乘以 $(1-t_5)/(t_6-t_5)=0$ 留给下标 $5$，乘以 $(t_6-1)/(t_6-t_5)=1$ 给下标 $4$。到二次层时，由 $t_4=1$、$t_6=3$，下标 $4$ 的极限乘以 $(1-t_4)/(t_6-t_4)=0$ 留给下标 $4$，乘以 $(t_6-1)/(t_6-t_4)=1$ 给下标 $3$。

因此二次层的左、右极限向量依次为
$$
(0,0,1,0,0,0),\qquad (0,0,0,1,0,0).
$$
有限和可以逐项取极限，所以 $F(1^-)=c_2$，$F(1^+)=c_3$。命题 2.5 还给出 $F(1)=F(1^+)$。故 $F$ 在 $1$ 处连续的充要条件是 $c_2=c_3$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。**

**证明。** 若 $i>k$，则 $t_i\ge t_{k+1}>x$；若 $k>i+p$，则 $t_{i+p+1}\le t_k<x$。两种情况下，命题 2.2 都给出 $N_{i,p}(x)=0$。下面对次数归纳，证明 $i\le k\le i+p$ 时严格为正。

当 $p=0$ 时，条件就是 $i=k$，此时按定义 2.1 有 $N_{k,0}(x)=1$。设 $p\ge1$，结论对 $p-1$ 次已成立。若 $i\le k<i+p$，则 $i\le k\le i+p-1$，因此 $N_{i,p-1}(x)>0$。又有
$$
t_i\le t_k<x<t_{k+1}\le t_{i+p},
$$
故递推的第一项严格为正。若 $k=i+p$，则 $i+1\le k=(i+1)+(p-1)$，因此 $N_{i+1,p-1}(x)>0$。这时
$$
t_{i+1}\le t_k<x<t_{k+1}=t_{i+p+1},
$$
故递推的第二项严格为正。另一项在两种情形下都非负，理由与命题 2.2 的证明相同，因而总和严格为正。

满足条件的下标恰是 $k-p\le i\le k$ 中的合法下标。若 $p\le k\le m-p-1$，这整段整数下标都合法，一共有 $p+1$ 个。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。**

**证明。** 由命题 2.2，各项非负，故 $S_p(x)\ge0$。零次的非空半开小段互不相交，所以定义 2.1 给出 $S_0(x)\le1$。

对 $p\ge1$，按命题 2.3 证明中的办法，将 $S_p(x)$ 按低一次函数归并。这一步对任何实数 $x$ 都可以做。中间下标仍有两项，合起来恰等于对应的 $N_{j,p-1}(x)$；共同分母为零时，该低一次函数按命题 2.2 本来就是零。两端下标各只收到一个系数。在对应的低一次函数非零时，命题 2.2 的半开范围保证这个系数在 $[0,1]$ 内；低一次函数为零时，无论该项是乘以系数还是依定义省去，贡献都为零。因此两端的贡献各自不超过对应的低一次函数，得到
$$
S_p(x)\le S_{p-1}(x)\le\cdots\le S_0(x)\le1.
$$

现在设 $x$ 不是结点。若 $t_p<x<t_{m-p}$，命题 2.3 直接给出 $S_p(x)=1$。反过来，若 $x$ 在整列结点的范围之外，命题 2.2 给出 $S_p(x)=0$。若 $x$ 在范围之内，则存在 $k$ 使 $t_k<x<t_{k+1}$。在 $p=0$ 时这已经是 $t_p<x<t_{m-p}$。对 $p\ge1$，若 $x$ 不在所求区间，则至少有下面一种情形：

- 若 $x<t_p$，则 $k\le p-1$。由练习 2.4，$N_{0,p-1}(x)>0$，但它在 $S_p(x)$ 中只乘了 $(x-t_0)/(t_p-t_0)<1$。
- 若 $x>t_{m-p}$，则 $m-p\le k\le m-1$。由练习 2.4，$N_{m-p,p-1}(x)>0$，但它在 $S_p(x)$ 中只乘了 $(t_m-x)/(t_m-t_{m-p})<1$。

这两个分式在各自情形下的分母均为正。任何一种情形都会使前面的比较严格，即 $S_p(x)<S_{p-1}(x)\le1$。因此不在结点上的 $x$ 若使 $S_p(x)=1$，就必有 $t_p<x<t_{m-p}$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $t_2=1\le 2<5=t_3$，所以 $k=2$。唯一需要插值的是
$$
\alpha_2=\frac{2-1}{5-1}=\frac14,\qquad
Q_2=\frac34(-2)+\frac14\cdot 6=0.
$$
由命题 3.3，$\widetilde T=(-2,-2,1,2,5,5)$，$Q=(4,-2,0,6)$。

用命题 3.2 的一次公式，旧曲线为
$$
S(x)=
\begin{cases}
4-2(x+2),&-2\le x<1,\\
-2+2(x-1),&1\le x<5.
\end{cases}
$$
新曲线为
$$
\widetilde S(x)=
\begin{cases}
4-2(x+2),&-2\le x<1,\\
-2+2(x-1),&1\le x<2,\\
2(x-2),&2\le x<5.
\end{cases}
$$
因为 $2(x-2)=-2+2(x-1)$，两式在 $[-2,5)$ 逐段相等，包括新结点 $2$。在 $5$ 处，两者都用左极限补值，均为 $6$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $t_3=t_4=2<t_5=5$，故 $k=4$。式 (3.2) 中 $\alpha_3=\alpha_4=0$，于是
$$
\widetilde T=(0,0,0,2,2,2,5,5,5),\qquad Q=(1,-1,4,4,2,-2).
$$
在新向量中，$[0,2)$ 的小段下标为 $j=2$。式 (3.1) 给出三元组 $(Q_0,Q_1,Q_2)=(1,-1,4)$，因为首项的插值权重为 $0$，末项的插值权重为 $1$。同样，$[2,5)$ 的小段下标为 $j=5$，三元组为 $(Q_3,Q_4,Q_5)=(4,2,-2)$。所以在 $2$ 的左极限是 $Q_2=4$，按右侧小段起始值取到的函数值是 $Q_3=4$。

只给 $Q_3$ 加 $1$ 后，左段不变，左极限仍为 $4$；右段的三元组变为 $(5,2,-2)$，在 $2$ 的取值变为 $5$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 此时 $k=3$、$\widetilde T=(0,0,0,1,2,3,6,6,6)$。式 (3.2) 给出
$$
\alpha_2=\frac{2-0}{3-0}=\frac23,\qquad
\alpha_3=\frac{2-1}{6-1}=\frac15.
$$
由式 (3.3)，
$$
B^T_{2,2}=\frac23 B^{\widetilde T}_{2,2}+\frac45 B^{\widetilde T}_{3,2}.
$$

用旧向量计算，令 $P_2=1$，其余系数为零。$x=2$ 落在 $[1,3)$ 内，式 (3.1) 给出三元组 $(\tfrac13,1,\tfrac35)$，归一化坐标为 $z=\tfrac12$，故
$$
B^T_{2,2}(2)=\frac14\cdot\frac13+\frac12+\frac14\cdot\frac35
=\frac{11}{15}.
$$
用新向量计算时，$2$ 是 $[2,3)$ 的左端点。该段的首项按式 (3.1)，用权重 $\frac{2-1}{3-1}=\tfrac12$ 在 $Q_2=\tfrac23$ 和 $Q_3=\tfrac45$ 之间插值，也得到 $\frac12(\tfrac23+\tfrac45)=\tfrac{11}{15}$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** $t_3=2\le 4<5=t_4$，故 $k=3$。由式 (3.2)，$\alpha_3=(4-2)/(5-2)=\tfrac23$，所以 $Q_3=\tfrac13\cdot 7+\tfrac23\cdot 1=3$，新系数为 $(-1,3,7,3,1)$。

按命题 3.2，旧曲线在 $[0,2)$ 从 $-1$ 连到 $3$，在 $[2,5)$ 从 $7$ 连到 $1$。新曲线在 $[0,2)$ 仍从 $-1$ 连到 $3$，随后在 $[2,4)$ 从 $7$ 连到 $3$，在 $[4,5)$ 从 $3$ 连到 $1$。因此插入前后，在 $2$ 的左极限都为 $3$、取值都为 $7$，跳跃没有消失。在 $5$ 处按左极限取值，两者都为 $1$。

若改在 $2$ 插入，$2$ 的重数会从 $2$ 变为 $3$，超过定义 3.1 对一次样条规定的上限。形式递推所用的结点列为 $(0,0,2,2,2,5,5)$，其中下标为 $2$ 的一次函数使用局部结点 $(2,2,2)$，两项的分母都为零，故该函数恒为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** $k=3$，两个插值权重为 $\alpha_2=\tfrac57$ 和 $\alpha_3=\tfrac12$。由命题 3.3，从旧系数插入得到的新系数须满足
$$
Q_0=P_0,\qquad Q_1=P_1,\qquad
Q_2=\frac27P_1+\frac57P_2,\qquad
Q_3=\frac12(P_2+P_3),\qquad Q_4=P_3.
$$
如果给定的 $Q$ 所表示的曲线也能用 $T$ 表示，那么把那组旧系数按此式变换，所得新系数也表示同一曲线。命题 3.2 对 $\widetilde T$ 的唯一性说明，变换结果必须就是给定的 $Q$。解出
$$
(P_0,P_1,P_2,P_3)=(Q_0,Q_1,2Q_3-Q_4,Q_4),
$$
再代入关于 $Q_2$ 的式子，得到必要条件
$$
7Q_2=2Q_1+5(2Q_3-Q_4).
$$
反过来，若该条件成立，取上面解出的旧系数，则五个变换式全部成立。按命题 3.3，两套系数表示同一条曲线，所以条件也充分。

给定 $Q=(1,0,3,4,2)$ 时，等式右边是 $30$，而原来的 $7Q_2=21$。只改 $Q_2$ 时，应改成 $\tfrac{30}{7}$；对应的旧系数为 $(1,0,6,2)$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 令 $h=b-a>0$，$t=(x-a)/h$。展开命题 4.2 的四个基函数，式（4.1）中 $t^3$ 的系数为
$$
2y_a+hm_a-2y_b+hm_b=h(m_a+m_b)-2(y_b-y_a).
$$
由于 $x$ 与 $t$ 之间的变换是斜率非零的仿射变换，次数不超过二当且仅当这个系数为零，即
$$
m_a+m_b=2\frac{y_b-y_a}{b-a}.
$$
若 $p$ 的次数不超过一，那么它是连接两个端点值的仿射函数，斜率必为 $(y_b-y_a)/(b-a)$。反过来，如果 $m_a=m_b=(y_b-y_a)/(b-a)$，这条直线满足四条端点条件，由命题 4.2 的唯一性，它就是 $p$。

给定的数值数据满足 $m_a+m_b=2$，恰等于割线斜率的两倍；但两端斜率不同，所以 $p$ 恰为二次。由左端两条条件可写成 $p(x)=2-(x-1)+A(x-1)^2$。代入 $p(4)=5$ 得 $A=2/3$，故
$$
p(x)=2-(x-1)+\frac23(x-1)^2,\qquad
p\left(\frac52\right)=2,\qquad
p'\left(\frac52\right)=1.
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 两段长度分别为 $1$ 和 $2$。记左段多项式为 $p_0$，右段为 $p_1$，并在右段令 $t=(x-1)/2$。用命题 4.2 得
$$
\begin{aligned}
p_0(x)&=(3-m)x^2+(m-2)x^3,\\
p_1(x)&=1+2mt-4mt^2+(2+2m)t^3.
\end{aligned}
$$
由命题 4.4，任意 $m$ 都给出 $C^1$ 的 $S$，且 $S'(1)=m$。所以 $S'$ 在 $1$ 处的左右差商极限分别是 $p_0''(1)$ 和 $p_1''(1)$。计算时，右段对 $x$ 求两次导数要乘 $1/2^2$，于是
$$
p_0''(1)=4m-6,\qquad p_1''(1)=-2m.
$$
这两个极限相等当且仅当 $m=1$。相等时，不仅 $S''(1)$ 存在，而且两段的二阶导数都连续地趋于这个共同值，所以 $S\in C^2([0,3])$。

当 $m=1$ 时，左段三阶导数为 $-6$，右段三阶导数为 $6\cdot4/2^3=3$。因此 $S''$ 在 $1$ 处的左右差商极限不同，$S$ 不属于 $C^3([0,3])$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 记 $h=b-a$，$d=y_b-y_a>0$，令
$$
q(t)=\frac{p(a+ht)-y_a}{d},\qquad \lambda=\frac{hm}{d}.
$$
变量变换和值的缩放都是递增的，所以 $q$ 非减当且仅当 $p$ 非减。$q$ 在 $0,1$ 处的值分别为 $0,1$，两端导数都是 $\lambda$。用命题 4.2 得
$$
q(t)=H_{01}(t)+\lambda\bigl(H_{10}(t)+H_{11}(t)\bigr),\qquad
q'(t)=\lambda+6(1-\lambda)t(1-t).
$$
非减函数的内部差商极限非负；反过来，若内部导数非负，对任意两个不同的点用中值定理，就得到较右点的函数值不小于较左点。由于 $q'$ 连续，检查内部导数非负等价于检查整个 $[0,1]$ 上的最小导数非负。

若 $\lambda\le1$，最小值在端点取得，等于 $\lambda$，所以须有 $\lambda\ge0$。若 $\lambda>1$，因为 $t(1-t)$ 在中点取得最大值 $1/4$，最小导数为 $(3-\lambda)/2$，所以须有 $\lambda\le3$。合起来即
$$
0\le m\le 3\frac{y_b-y_a}{b-a}.
$$
对于 $0\le\lambda\le1$，内部的 $q'$ 严格为正，包括 $\lambda=0$ 时。对于 $1<\lambda<3$，最小值也严格为正。只有 $\lambda=3$ 时，$q'$ 在内部为零，且只在 $t=1/2$ 处为零。换回原变量，就是 $m=3(y_b-y_a)/(b-a)$ 时的 $x=(a+b)/2$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 记 $h_i=x_{i+1}-x_i>0$。由命题 4.4，$S$ 的每段都取自该段两端的 Hermite 数据。因为 $f^{(4)}=24$，命题 4.6 在每段上给出
$$
f(x)-S(x)=(x-x_i)^2(x-x_{i+1})^2,\qquad x\in[x_i,x_{i+1}],
$$
其中两端的等式由插值条件保证。乘积非负，并在该段中点达到最大值 $h_i^4/16$。因此全区间的最大绝对误差为
$$
\frac{1}{16}\left(\max_{0\le i<n}h_i\right)^4.
$$
所有段长的和为 $b-a$，所以最大段长至少为平均段长 $(b-a)/n$。若最大值等于平均值，则每一段都必须等于平均值，否则总长会小于 $b-a$。因此唯一的最优节点选择是 $x_i=a+i(b-a)/n$，最小误差是
$$
\frac{(b-a)^4}{16n^4}.
$$
取 $n=1$ 就得到式（4.3）取等的情形：$M=24$，误差恰为 $(b-a)^4/16$，所以常数 $1/384$ 不能改小。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 令 $t=(x-a)/h$。将命题 4.2 的两条重建公式相减，端点值的贡献全部抵消，得
$$
\widetilde p(x)-p(x)=h\bigl(\varepsilon_aH_{10}(t)+\varepsilon_bH_{11}(t)\bigr).
$$
在 $[0,1]$ 上，$H_{10}(t)=t(1-t)^2\ge0$，$H_{11}(t)=-t^2(1-t)\le0$，故
$$
|\widetilde p(x)-p(x)|
\le h\delta\,t(1-t)\bigl((1-t)+t\bigr)
\le \frac{h\delta}{4}.
$$
取 $\varepsilon_a=-\delta,\varepsilon_b=\delta$，在中点 $t=1/2$ 有 $\widetilde p-p=-h\delta/4$，所以上界可达到。

在第二问的假设下，结合式（4.3）和三角不等式，有
$$
\max_{x\in[a,b]}|f(x)-\widetilde p(x)|
\le \frac{Mh^4}{384}+\frac{h\delta}{4}.
$$
要检验两项能否同时取到，取 $f(s)=\frac{M}{24}(s-a)^2(s-b)^2$。它的四阶导数恒为 $M$，两端的值与斜率全为零，所以命题 4.2 给出的 $p$ 为零。在中点，$f-p=Mh^4/384$。仍取 $\varepsilon_a=-\delta,\varepsilon_b=\delta$，此处 $p-\widetilde p=h\delta/4$，两项同号相加，恰好达到所给上界。这一构造也包括 $M=0$ 或 $\delta=0$ 的情形。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 记右端斜率为 $q$。由式（5.2），能量为 $4(1+q+q^2)=4(q+1/2)^2+3$。最优的 $q$ 为 $-1/2$，代入第四章的 Hermite 基函数得
$$
S(x)=x-\tfrac32 x^2+\tfrac12 x^3.
$$
二阶导数是 $3x-3$，右端为零，左端为 $-3$。因为左端斜率已被规定，定理 5.3 不要求左端二阶导数为零；右端斜率自由，必须满足自然条件。该定理也证明 $3$ 是整个比较类的最小能量。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 两个区间的割线斜率都是 $1$。设中点斜率为 $u$，两段的能量分别是 $4(1-(u-1)+(u-1)^2)$，故总和为 $8(u-3/2)^2+6$。最优的 $u$ 为 $3/2$。两段的二阶导数在中点的值分别是 $-2+4(u-1)$、$-4(u-1)+2$，此时都为零。定理 5.3 因此给出全比较类的最小能量 $6$。此曲线在左、右端处的二阶导数分别为 $3,-3$，不是自然样条。去掉端点斜率要求后，直线 $f(x)=x$ 合法且能量为零，确实达到更小的最小值。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 令 $t=x-1/2$、$H(x)=x(1-x)$。由于 $\alpha>1$，$|t|^\alpha$ 的一阶导数连续，过中点时趋于零，所以 $g_\alpha\in C^1$。在 $t\ne0$ 时，
$$
g_\alpha''(x)=H(x)\alpha(\alpha-1)|t|^{\alpha-2}
    +2H'(x)\alpha\,\operatorname{sgn}(t)|t|^{\alpha-1}
    +H''(x)|t|^\alpha.
$$
所有项都可积，因为最奇异的一项指数 $\alpha-2>-1$。在中点两侧先用微积分基本定理，再令内端趋于中点；由 $g_\alpha'$ 连续，可将两个积分公式拼成全区间的公式。这说明 $g_\alpha'$ 是可积函数的积分加常数，故绝对连续。

由于 $H(1/2)=1/4$，在足够靠近中点的位置，$|g_\alpha''|$ 上下都受正的常数倍 $|t|^{\alpha-2}$ 控制：其余两项相对该幂分别趋于零。它的二阶导数因此无界，不能用有限个闭子区间把它改成逐段 $C^2$。平方可积恰等价于 $2\alpha-4>-1$，也就是 $\alpha>3/2$；在等号时平方积分仍发散。结合端点值为零，便得到所求条件。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 记中点斜率为 $u$。第一段割线斜率为 $1$，第二段为 $-1$。按式（5.2），两个不加权的能量分别为 $4(u^2-3u+3)$ 和 $4(u^2+3u+3)$。加权之和等于 $12(u+1/2)^2+33$，故取 $u=-1/2$。此时两侧二阶导数分别是 $4u-6=-8$ 和 $-4u-6=-4$，不相同。

对任意另一条比较曲线与该曲线的差 $g$，在两段分别展开能量并积分。因 $g$ 的三个节点值及两端的 $g'$ 均为零，线性项只剩 $2(s''(1^-)-2s''(1^+))g'(1)=0$。因此能量差恰是 $\mathcal E_w(g)\ge0$。若等号成立，$g''=0$ 几乎处处，再用绝对连续与端点值即得 $g=0$。连续的是刚度乘以二阶导数：左侧 $1\cdot(-8)$ 和右侧 $2\cdot(-4)$ 一致；增加权重后不必再要求二阶导数本身匹配。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 定理 5.3 的证明给出 $\Delta=\mathcal E(g)=\sum_i\Delta_i$。任选第 $i$ 段。$g$ 在两端均为零，且连续可导，故由罗尔定理存在内点 $\xi$ 使 $g'(\xi)=0$。由 $g'$ 绝对连续，
$$
|g'(x)|=\left|\int_{\xi}^{x}g''(t)\,\mathrm dt\right|
\le\sqrt{|x-\xi|}\sqrt{\Delta_i}\le\sqrt{\ell_i\Delta_i}.
$$
再取距 $x$ 最近的节点端点 $e$，用 $g(e)=0$ 沿直线区间积分 $g'$，得到 $|g(x)|\le |x-e|\sqrt{\ell_i\Delta_i}\le(\ell_i^{3/2}/2)\sqrt{\Delta_i}$。局部误差由差曲线 $g$ 在本段的弯曲能量 $\Delta_i$ 控制，不必把其他区间的贡献也计入。因为 $\Delta_i\le\Delta$，对固定的数据节点，若 $\Delta$ 趋零，曲线和斜率都在全区间上一致趋近于最优者。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　题解。** 这里只有一个内节点，$D=d^{\mathsf T}$，$R=((h_1+h_2)/3)$。令 $\rho=3/(h_1+h_2)$，由命题 6.3 得 $K=\rho dd^{\mathsf T}$。平滑方程左乘 $W^{-1}$ 后写成
$$
\widehat z=y-\lambda\rho W^{-1}d(d^{\mathsf T}\widehat z).
$$
再左乘 $d^{\mathsf T}$ 解出那个标量，得到
$$
\widehat z=y-\frac{\lambda\rho\,d^{\mathsf T}y}{1+\lambda\rho\,d^{\mathsf T}W^{-1}d}W^{-1}d.
$$
题给数据满足 $\rho=1$、$d=(1,-3/2,1/2)^{\mathsf T}$、$W^{-1}d=(1,-3/4,1/2)^{\mathsf T}$。内积 $d^{\mathsf T}W^{-1}d=19/8$，$d^{\mathsf T}y=5/2$。在 $\lambda=1$ 时，乘在 $W^{-1}d$ 前的系数是 $(5/2)/(27/8)=20/27$，于是
$$
\widehat z=(7/27,\ -4/9,\ -10/27)^{\mathsf T}.
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　题解。** 只有位置 $1$ 与 $2$ 的读数计入损失。经过 $(1,2)$ 和 $(2,-1)$ 的直线是 $f(x)=5-3x$；两个正权点都没有误差，弯曲能量也为零，因此达到最小目标值 $0$。任何达到零的曲线必须曲率在几乎处处为零；由于导数绝对连续，它必是同一条过两个数据点的直线。外端拟合值 $5,-4$ 与两个零权读数无关。

若 $w_3$ 也改为零，仍能取到最小值 $0$，但只需曲线为仿射函数并通过 $(1,2)$，即所有 $f(x)=2+d(x-1)$（$d\in\mathbb R$）均最优。矩阵 $K$ 的零空间中含节点值向量 $(x_i-1)_i$，它在唯一保留的节点取零，也在 $W$ 的零空间中，所以 $W+\lambda K$ 有非零核，不再正定。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　题解。** 令新曲线为 $\widetilde f(x')=f((x'-\alpha)/\beta)$。各对应节点的预测值不变，所以数据项完全相同。二阶导数满足 $\widetilde f''(x')=\beta^{-2} f''((x'-\alpha)/\beta)$，积分换元为 $\mathrm dx'=\beta\,\mathrm dx$，故
$$
B(\widetilde f)=\beta^{-3}B(f).
$$
在新问题取 $\widetilde\lambda=\beta^3\lambda$ 时，整个新目标值就等于旧目标值。重新参数化是两个比较空间之间的双射，所以两条最优曲线也恰好对应。$\beta=2$ 时弯曲能量变为原来的 $1/8$，惩罚参数相应乘以 $8$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　题解。** 把最优方程写成 $W(y-\widehat z)=\lambda K\widehat z$。左乘常数向量或坐标向量的转置，因为两者都属于 $\ker K$、且 $K$ 对称，右侧都为零，给出两条加权正交条件。令 $u_i=c+d x_i$，则
$$
(W+\lambda K)(\widehat z+u)=Wy+Wu=W(y+u),
$$
因为 $Ku=0$。由最优节点值的唯一性，$\widehat z+u$ 是新拟合值；自然样条构造对节点值线性，且对应 $u$ 的样条就是直线 $c+dx$，所以新曲线恰是旧曲线加这条直线。直线的二阶导数为零，弯曲能量没有变化。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　题解。** 对任意 $g\in\mathcal H$，$J_\lambda(s+\varepsilon g)$ 在 $\varepsilon=0$ 处最小，所以其一次项为零。展开同一个二次式并令 $\varepsilon=1$，得到
$$
J_\lambda(s+g)-J_\lambda(s)=\sum_i w_i g(x_i)^2+\lambda\int_a^b |g''|^2\,\mathrm dx.
$$
因此 $|g(a)|\le\sqrt{\Delta/w_1}$、$|g(b)|\le\sqrt{\Delta/w_n}$，并且 $\|g''\|_2\le\sqrt{\Delta/\lambda}$。设 $\ell$ 为连接两端值的直线，$u=g-\ell$，则 $u(a)=u(b)=0$，且 $u''=g''$。由 Rolle 定理存在 $\xi\in(a,b)$ 使 $u'(\xi)=0$；由 $u'$ 绝对连续和柯西–施瓦茨不等式，
$$
|u'(x)|=\left|\int_\xi^x u''(t)\,\mathrm dt\right|
\le \sqrt{b-a}\,\|g''\|_2.
$$
从 $x$ 到较近端点积分，路长不超过 $(b-a)/2$，故 $|u(x)|\le (b-a)^{3/2}\|g''\|_2/2$。又 $\|\ell\|_\infty=\max(|g(a)|,|g(b)|)$，两项相加得到题中上界。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1　题解。** 第六章例题 6.6 与定理 7.2 给出两个单位特征值，以及一个缩小为 $q=(1+9\lambda)^{-1}$ 的方向。要使迹等于 $5/2$，应取 $q=1/2$，即 $\lambda=1/9$。这一参数下，三个特征值为 $1,1,1/2$。代入例题 7.5 的 $S_\lambda=I-(1-q)dd^{\mathsf T}/6$，得到三个杠杆为
$$
(1-1/12,\ 1-4/12,\ 1-1/12)=(11/12,\ 2/3,\ 11/12).
$$
三者之和与特征值之和均为 $5/2$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2　题解。** 每次删去一个点，剩余两点都可由一条直线插值，从而损失和弯曲能量同时为零。所以对任意正 $\lambda$，最优预测由剩余两点连线给出。依次删掉 $0,1,3$ 后，留出点的预测值分别是 $-3/2,2/3,-5$，因此残差为 $(5/2,-5/3,5)$。按定义 7.4，
$$
\mathrm{CV}(\lambda)=\frac13\left(\frac{25}{4}+2\frac{25}{9}+25\right)=\frac{1325}{108}.
$$
为在 $\lambda=1$ 核对，练习 6.1 的线性方程给出 $S_\lambda=I-\tfrac8{27}(W^{-1}d)d^{\mathsf T}$。于是 $1-\ell_i$ 依次为 $8/27,1/3,2/27$。完整拟合的残差向量由该题的拟合值给出 $(20/27,-15/27,10/27)$。逐个除以对应分母，得到 $5/2,-5/3,5$，与直接删点一致。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3　题解。** 由定理 7.2，极限节点值来自加权最小二乘直线 $c+dx$。其正规条件为
$$
\sum_i w_i(y_i-c-dx_i)=0,\qquad
\sum_i w_i x_i(y_i-c-dx_i)=0 .
$$
题中 $\sum_i w_i=4$、$\sum_i w_i x_i=4$、$\sum_i w_i x_i^2=6$，同时 $\sum_i w_i y_i=5$、$\sum_i w_i x_i y_i=6$。所以 $4c+4d=5,\ 4c+6d=6$，解得 $d=1/2,c=3/4$，极限拟合值为 $(3/4,5/4,7/4)$。残差是 $(-3/4,3/4,-3/4)$。加权求和为 $-3/4+2(3/4)-3/4=0$，加权乘上坐标后求和为 $2(3/4)+2(-3/4)=0$，两个条件均成立。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4　题解。** 写 $\widetilde y=W^{1/2}y$、$\widetilde y'=W^{1/2}y'$、$\widetilde\mu=W^{1/2}\mu$，变换后的两份噪声均值为零、协方差为 $\sigma^2 I$，且彼此独立。拟合值变成 $A_\lambda\widetilde y$。共同的确定性偏差为 $(I-A_\lambda)\widetilde\mu$，其平方范数在两个误差期望相减时抵消。训练残差的随机部分为 $(I-A_\lambda)\widetilde\varepsilon$，其平均平方范数为 $\sigma^2\operatorname{tr}((I-A_\lambda)^2)$，因为 $A_\lambda$ 对称。新读数误差的随机部分为 $\widetilde\varepsilon'-A_\lambda\widetilde\varepsilon$，独立性使交叉项的期望为零，故相应平方范数期望为 $\sigma^2(n+\operatorname{tr}(A_\lambda^2))$。两者相减为 $2\sigma^2\operatorname{tr}(A_\lambda)=2\sigma^2\mathrm{df}(\lambda)$。推导只用均值、协方差与两次读数的独立性。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5　题解。** 四节点情形有
$$
D=\begin{pmatrix}1&-2&1&0\\0&1&-2&1\end{pmatrix},\quad
DD^{\mathsf T}=\begin{pmatrix}6&-4\\-4&6\end{pmatrix},\quad
R=\begin{pmatrix}2/3&1/6\\1/6&2/3\end{pmatrix}.
$$
令 $B=R^{-1/2}D$。若 $B^{\mathsf T}Bv=\kappa v$ 且 $\kappa>0$，则 $Bv\ne0$ 并满足 $BB^{\mathsf T}(Bv)=\kappa(Bv)$；反方向用 $B^{\mathsf T}$。因此它们的非零特征值相同，且对应特征子空间的维数也相同。在向量 $(1,1)^{\mathsf T}$ 和 $(1,-1)^{\mathsf T}$ 上，$DD^{\mathsf T}$ 的特征值分别是 $2,10$，$R$ 的特征值分别为 $5/6,1/2$。由同一基底下 $R^{-1/2}DD^{\mathsf T}R^{-1/2}$ 的对角表示，$K$ 的两个正特征值是 $12/5$、$20$。单位权重下，定理 7.2 给出
$$
\mathrm{df}(\lambda)=2+\frac{1}{1+(12/5)\lambda}+\frac{1}{1+20\lambda}.
$$
令两分数的和为 $1$，展开分母，得 $48\lambda^2=1$。因此唯一的正参数是 $\lambda=1/(4\sqrt3)$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 两个割线斜率为 $1/a,-1/b$，循环矩阵的两个对角元都为 $2(a+b)$，两个非对角元都为 $a+b$。两式相加有 $M_0+M_1=0$，第一式再给 $M_0=6(1/a+1/b)/(a+b)=6/(ab)$。故 $M_1=-6/(ab)$。首段左右斜率分别为 $1/a-a(2M_0+M_1)/6$ 与 $1/a+a(M_0+2M_1)/6$，都等于 $1/a-1/b$；另段的两端因式 (8.1) 也与这些值相同。按式 (8.3) 每段括号等于 $M_0^2$，所以总能量是 $(a+b)M_0^2/3=12(a+b)/(a^2b^2)$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 固定节点 $x_k$，构造周期的分段 Hermite 曲线 $v$，令每个节点值为零，斜率除 $x_k$ 为 $1$ 外全部为零。若 $k=0$，断开的区间表示中在 $x_0$ 和 $x_n$ 都指定斜率为 $1$，两者是同一个节点，故延拓后仍为 $C^1$ 周期函数。对任意实 $\epsilon$，$s+\epsilon v$ 都在比较类内，所以能量关于 $\epsilon$ 的一次项必须为零。逐段分部积分，并用所有节点上 $v=0$，有
$$
\mathcal E(s+\epsilon v)-\mathcal E(s)
=2\epsilon\sum_i (s''(x_i^-)-s''(x_i^+))v'(x_i)+\epsilon^2\mathcal E(v).
$$
周期接缝的左值是最后一段的右值，右值是首段的左值，二者乘同一个 $v'(x_0)$。构造让一次项只含第 $k$ 个接缝，故该处两侧二阶导数相等。逐点可得全部匹配条件。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 段长为 $(1,2,1)$，割线斜率为 $(1,-1/2,0)$。循环系统为
$$
\begin{pmatrix}4&1&1\\1&6&2\\1&2&6\end{pmatrix}M
=\begin{pmatrix}6\\-9\\3\end{pmatrix}.
$$
后两式相减得 $M_1-M_2=-3$，相加得 $2M_0+8(M_1+M_2)=-6$。用第一式消去后两项之和，得 $M_0=9/5,M_1=-21/10,M_2=9/10$。能量 $M^{\mathsf T}Dy=9/5+(3/2)(21/10)+(1/2)(9/10)=27/5$。从首段左端求斜率得 $1-(2M_0+M_1)/6=3/4$；从末段右端得 $(M_2+2M_0)/6=3/4$，所以接缝两侧确实一致。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 写 $\Delta M=M-\widetilde M$、$\Delta d=d-\widetilde d$。由数据界 $|\Delta d_i|\le 2\varepsilon/h_i$。在 $|\Delta M_i|$ 最大的一行，式 (8.1) 及三角不等式给出
$$
(h_{i-1}+h_i)|\Delta M_i|\le6|\Delta d_i-\Delta d_{i-1}|
\le12\varepsilon(1/h_i+1/h_{i-1}).
$$
约去 $h_{i-1}+h_i$ 即得所求全局界。若各段都长 $h$，则式 (8.2) 中线性数据项误差至多 $\varepsilon$，而两个二阶导数系数的绝对值和为
$$
\frac{h^2}{6}\bigl(1-(1-t)^3-t^3\bigr)
=\frac{h^2}{2}t(1-t)\le h^2/8.
$$
乘上 $12\varepsilon/h^2$，相加得到 $\|\Delta s\|_\infty\le(5/2)\varepsilon$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 新节点为 $\widetilde x_i=x_0+\alpha(x_i-x_0)$。设 $\widetilde s(x)=s(x_0+(x-x_0)/\alpha)$，它是周期 $\alpha L$ 的 $C^2$ 分段三次函数，穿过全部新节点；由命题 8.1 唯一性即是新样条。其二阶导数为 $\alpha^{-2}s''$ 在相应旧点处的值，积分变量贡献一个因子 $\alpha$，故 $\mathcal E(\widetilde s)=\alpha^{-3}\mathcal E(s)$。矩阵中 $\widetilde h_i=\alpha h_i$，所以 $\widetilde D=\alpha^{-1}D$、$\widetilde B=\alpha B$、$\widetilde K=\alpha^{-3}K$。用未变的节点向量代入，同样得到能量缩放。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 写 $\theta=\omega h$、$c=\cos\theta$。左右节点值之和为 $2cy_i$，故循环矩阵 $M_{i-1}+4M_i+M_{i+1}$ 对 $y$ 的特征值为 $4+2c$。右端 $6D_h f(x_i)$ 等于 $12(c-1)y_i/h^2$，因而
$$
M_i=-\frac{6(1-c)}{h^2(2+c)}\, y_i.
$$
这是按模 $n$ 取值，即使采样后落在常数方向，公式仍给出正确的零二阶导数。对固定 $\omega$、$h\to0$，代入 $1-c=\theta^2/2-\theta^4/24+O(\theta^6)$、$2+c=3-\theta^2/2+O(\theta^4)$，得到 $M_i=-\omega^2(1+\theta^2/12+O(\theta^4))y_i$。而 $f''(x_i)=-\omega^2y_i$，故差为 $-\omega^4h^2y_i/12+O(h^4)$。因 $|y_i|\le1$，余量对节点一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 该函数两端为零且 $u''=-1$，最大值在 $x=h/2$，为 $h^2/8$。又有 $u'(x)=h/2-x$，两端取绝对值 $h/2$。所以只要求两端为零、以 $\|u''\|_\infty$ 控制这两种误差时，系数 $1/8$ 与 $1/2$ 都不能普遍缩小。但周期插值误差还有整体连续、周期和循环方程的结构，未必能在每一次估计中同时取到等号。单段抛物线不是整套误差不等式的等号例。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 节点向量写为
$$
y=2(1,1,1,1)+(1,0,-1,0)+(1,-1,1,-1).
$$
这是常数、首频余弦和交替方向。式 (9.2) 在 $k=0,1,2,3$ 的值依次为 $0,6,48,6$；代入 $\lambda=1/6$，增益依次为 $1,1/2,1/9,1/2$。故
$$
\widehat z=(47/18,\;17/9,\;29/18,\;17/9),\qquad
\mathrm{df}=19/9,\qquad \ell_i=19/36.
$$
其中 $k=3$ 与 $k=1$ 具有相同增益，虽然该组数据在独立的首频正弦方向上没有分量，但有效自由度仍计入这个方向。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 在 $t=1/2$，式 (8.2) 的两项二阶导数系数均为 $-h^2/16$，且 $y_0=1,y_1=c=\cos\theta$。用练习 9.1 的 $M$ 倍数，得
$$
s(x_0+h/2)=\frac{1+c}{2}+\frac{3(1-c^2)}{8(2+c)}
=\frac{(1+c)(11+c)}{8(2+c)}.
$$
代入 $c=1-\theta^2/2+\theta^4/24+O(\theta^6)$，第一项是 $1-\theta^2/4+\theta^4/48+O(\theta^6)$，第二项是 $\theta^2/8-\theta^4/48+O(\theta^6)$，四阶项恰抵消。而精确值为 $\cos(\theta/2)=1-\theta^2/8+\theta^4/384+O(\theta^6)$。故差为 $-\omega^4h^4/384+O(h^6)$，首项非零。于是即使只研究固定的光滑周期函数，一般也不能把定理中函数一致误差的四次幂换成更高次幂。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 所有杠杆都等于 $\ell=\operatorname{tr}(S_\lambda)/n$。当 $\lambda\downarrow0$，对式 (9.3) 的有限个特征值展开得 $S_\lambda=I-\lambda H+O(\lambda^2)$，故 $y-\widehat z=\lambda Hy+O(\lambda^2)$、$1-\ell=\lambda\bar\eta+O(\lambda^2)$。$H$ 除常数方向外特征值都严格为正，所以 $\bar\eta>0$。带入留一公式得到
$$
\lim_{\lambda\downarrow0}\mathrm{CV}(\lambda)
=\frac{h}{n\bar\eta^2}\|Hy\|_2^2 .
$$
若数据不是常数，该值严格为正：训练残差的分子趋零时，用来扣除自我影响的分母也以同阶趋零。另一端只有常数方向保留，$\widehat z\to\bar y\,\mathbf1$，其中 $\bar y=\sum_i y_i/n$，$\ell\to1/n$，故
$$
\lim_{\lambda\to\infty}\mathrm{CV}(\lambda)
=\frac{h}{n(1-1/n)^2}\sum_i(y_i-\bar y)^2 .
$$
两个公式都在固定同一网格和数据的前提下成立。

</div>
