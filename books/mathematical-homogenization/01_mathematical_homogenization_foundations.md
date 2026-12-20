# 第一章　一维层状介质及有效系数

一根长为 $1$ 的细杆，左半段的导热系数是 $1$，右半段是 $4$。把左端维持在温度 $1$，右端维持在温度 $0$。如果想用一根均匀的杆代替它，乍看可以给两个系数取平均，得到 $5/2$。但若两段各分到一半温降，系数较大的右段就会比左段传过更多的热。接缝既不发热，也不能在稳态下积存热量，因此两段的温降必须重新分配。

再想象把这两层按比例缩短，在同样长的区间里反复排列。每一层里的温度变化仍有快有慢，但从两端看，整根杆是否越来越像一根均匀的杆？如果右端恰好落在某一层的中间，剩下的那一小截会不会改变答案？先算清一根有限长的杆，再来看周期缩短时哪些量会趋于稳定。

## 1.1 稳态为什么给出常通量

《偏微分方程》第一章用守恒和常系数导热定律导出一维热方程。这里令系数随位置分段变化，只研究无热源的稳态。
稳态是指温度不随时间改变。这里假定杆内没有热源，热也不从侧面进出。任取两个截面，夹在中间的一段既不产生热，也不积存热，所以从左截面流入多少，就要从右截面流出多少。把向右定为正方向，两截面处的热通量就必须相等。截面可以任意选，因此只需要一个数 $q$ 来表示通量。

**定义 1.1（周期分层系数）。** 设 $a:\mathbb R\to(0,\infty)$ 满足 $a(y+1)=a(y)$，且存在常数 $0<\lambda\le\Lambda<\infty$，使每个 $y\in\mathbb R$ 都满足 $\lambda\le a(y)\le\Lambda$。在一个周期内，要求存在有限分点 $0=t_0<t_1<\cdots<t_k=1$，使 $a$ 在每个 $(t_{i-1},t_i)$ 内连续，并在该段两端有有限的单侧极限。对任意 $\varepsilon>0$ 和 $\theta\in\mathbb R$，记
$$
a_{\varepsilon,\theta}(x)=a(x/\varepsilon+\theta).
$$
这里 $\varepsilon$ 是一个重复单元的长度，$\theta$ 指定杆的左端从单元的哪里开始。

每段只取一个常数，是这种系数最简单的情形；同一段内也可以连续变化。把周期分点换算到杆上的坐标，就得到模型的分点。有限长的杆只遇到有限多个这样的点。分点处的系数值只须满足周期性和上下界，不要求等于某一侧的极限。

**定义 1.2（定温边界的常通量解）。** 给定定义 1.1 的 $a_{\varepsilon,\theta}$、杆长 $L>0$ 和端温 $U_-,U_+\in\mathbb R$。常通量解是一个由温度 $u:[0,L]\to\mathbb R$ 和通量 $q\in\mathbb R$ 组成的二元组 $(u,q)$。要求 $u$ 在 $[0,L]$ 上连续，在相邻分点之间连续可导，并满足
$$
u(0)=U_-,\qquad u(L)=U_+,\qquad
-a_{\varepsilon,\theta}(x)u'(x)=q
$$
其中最后一个等式只在各开段内要求成立。

最后一个等式是本章采用的局部导热定律：温度向右下降时，通量向右。接缝处不另外规定温降，而是要求温度连续。斜率可以跳变；乘上各自的系数后，两侧给出的是同一个通量。这样既保留了每一层的差别，又不必在接缝处强求导数存在。

## 1.2 温降怎样分给各层

已知通量时，局部导热定律给出的斜率是 $-q/a_{\varepsilon,\theta}$。所以要把整根杆的温差加起来，应该积分的是系数的倒数。反过来，给定两端温度，这个积分也就决定了通量。

**命题 1.3（精确解）。** 设 $a$ 满足定义 1.1 的周期性、分段连续性和统一正上下界。对任意 $L>0$、$\varepsilon>0$ 和 $\theta,U_-,U_+\in\mathbb R$，定义 1.2 的问题恰有一个解。设
$$
R_{\varepsilon,\theta}(x)=\int_0^x\frac{dt}{a_{\varepsilon,\theta}(t)}
\qquad (0\le x\le L),
$$
则该解为
$$
q=-\frac{U_+-U_-}{R_{\varepsilon,\theta}(L)},\qquad
u(x)=U_-+(U_+-U_-)\frac{R_{\varepsilon,\theta}(x)}{R_{\varepsilon,\theta}(L)}.
$$

**证明。** 倒数在各开段内连续，具有有限单侧极限，并且介于 $1/\Lambda$ 和 $1/\lambda$ 之间。因此积分存在，分点上的有限个取值不影响积分。对 $0\le s\le t\le L$，
$$
\frac{t-s}{\Lambda}\le R_{\varepsilon,\theta}(t)-R_{\varepsilon,\theta}(s)
\le\frac{t-s}{\lambda}.
$$
这给出了 $R_{\varepsilon,\theta}$ 的连续性，也保证 $R_{\varepsilon,\theta}(L)>0$。在各开段内，被积函数连续，由微积分基本定理，$R_{\varepsilon,\theta}'(x)=1/a_{\varepsilon,\theta}(x)$。把命题中的公式代入，就得到两个端值和开段内的导热定律，故解存在。

反过来，若 $(u,q)$ 是一个解，按定义 1.2，函数 $u+qR_{\varepsilon,\theta}$ 在每个开段内的导数为零。由中值定理，它在每一段内为常数。由连续性，相邻两段的常数都等于它在共同分点的值，因而全杆上只有一个常数。左端值表明这个常数是 $U_-$，右端值便给出 $qR_{\varepsilon,\theta}(L)=U_--U_+$。这唯一确定 $q$，也唯一确定 $u$。

若两端等温，公式给出 $q=0$，温度处处等于端温。若左端较热，$q>0$；从 $s$ 到 $t$ 的温降就是 $q$ 乘以这段上的倒数积分。在常值层内，这个积分等于层长除以系数。因而，同样长的两层中，系数较小的那层要承担较大的温降。

**定义 1.4（有限区间的等效系数）。** 在命题 1.3 的系数和区间条件下，称
$$
A_{\varepsilon,\theta}(L)=\frac{L}{R_{\varepsilon,\theta}(L)}
$$
为这段杆的等效系数。它是唯一一个能让同长均匀杆在任意端温下都给出相同通量的常系数。事实上，命题 1.3 给出 $q=-A_{\varepsilon,\theta}(L)(U_+-U_-)/L$，这正是均匀杆的关系。两端等温时，不能从零通量反推系数，但上述积分定义仍然有效。

**例 1.5（两段各分到多少温降）。** 在 $[0,1)$ 上，令 $a$ 在 $[0,1/2)$ 取 $1$，在 $[1/2,1)$ 取 $4$，再以 $1$ 为周期延拓。取 $L=\varepsilon=1$、$\theta=0$、$U_-=1$、$U_+=0$，求通量、温度和等效系数。

**解。** 两段对 $R_{1,0}(1)$ 的贡献分别是 $1/2$ 和 $1/8$，总和为 $5/8$。由命题 1.3 和定义 1.4，
$$
q=A_{1,0}(1)=\frac85,\qquad
u(x)=
\begin{cases}
1-\dfrac85x,&0\le x\le \dfrac12,\\[4pt]
\dfrac15-\dfrac25\left(x-\dfrac12\right),&
\dfrac12\le x\le 1.
\end{cases}
$$
两条直线在接缝处都给出温度 $1/5$。左半段降了 $4/5$，右半段只降了 $1/5$；各段的负斜率乘以相应系数，都给出通量 $8/5$。所以开头猜的算术平均 $5/2$ 并不是等效系数。

## 1.3 整周期与边界余段

若从材料的固定分格点切开区间，左右边界都可能留下不完整的一格。不过，周期函数在任意一个完整周期上的积分都相同。因此可以从杆的左端直接数整周期，把没有数进去的部分统一留在右端。这样不必假定左端恰好对准某个分格点。

**引理 1.6（任意起点的周期积分）。** 设 $f:\mathbb R\to\mathbb R$ 有界，以 $1$ 为周期，且在一个周期内分段连续。记 $\bar f=\int_0^1 f(y)\,dy$。任取 $\theta\in\mathbb R$ 和 $h\ge0$，写 $h=N+r$，其中 $N=\lfloor h\rfloor$，$0\le r<1$。则
$$
\int_\theta^{\theta+h} f(y)\,dy
=h\bar f+\int_\theta^{\theta+r}\bigl(f(y)-\bar f\bigr)\,dy.
$$

**证明。** 先看长度为 $1$ 的区间。写 $\theta=j+s$，其中 $j\in\mathbb Z$、$0\le s<1$。由周期性，平移整数 $j$ 不改变积分。再在 $1$ 处切开，并把越过 $1$ 的部分向左平移一格，得到
$$
\int_\theta^{\theta+1} f(y)\,dy
=\int_s^1 f(y)\,dy+\int_0^s f(y)\,dy
=\bar f.
$$
对一般的 $h$，从 $\theta$ 起取 $N$ 个单位长区间，合计贡献 $N\bar f$；若 $N=0$，这一项为零。最后一段长为 $r$，向左平移整数 $N$ 后，其积分为 $\int_\theta^{\theta+r}f(y)\,dy$。把这一段的积分写成 $r\bar f$ 加上偏差，就得到所需等式。$r=0$ 时，余段积分为零。

**定理 1.7（有效系数是调和平均）。** 设 $a$ 满足定义 1.1 的周期性和分段连续性，且 $0<\lambda\le a(y)\le\Lambda<\infty$ 对每个 $y\in\mathbb R$ 成立。记
$$
b(y)=\frac1{a(y)},\qquad m=\int_0^1 b(y)\,dy,\qquad
A_*=\frac1m,\qquad D=\frac1\lambda-\frac1\Lambda.
$$
对任意 $L>0$、$\varepsilon>0$、$\theta\in\mathbb R$，以及任意 $x\in[0,L]$，记 $r_x=x/\varepsilon-\lfloor x/\varepsilon\rfloor$，则命题 1.3 中的积分满足
$$
R_{\varepsilon,\theta}(x)=xm+E(x),\qquad
E(x)=\varepsilon\int_\theta^{\theta+r_x}(b(y)-m)\,dy,\qquad
|E(x)|\le \varepsilon r_x D.
$$
定义 1.4 的等效系数满足
$$
\bigl|A_{\varepsilon,\theta}(L)-A_*\bigr|
\le \Lambda^2D\,\frac{\varepsilon r_L}{L}.
$$
因此，固定 $L>0$，当 $\varepsilon\to0^+$ 时，$A_{\varepsilon,\theta}(L)$ 对所有相位一致趋于 $A_*$。若 $L/\varepsilon$ 为整数，则不必取极限，等效系数已经等于 $A_*$。

**证明。** 在 $R_{\varepsilon,\theta}(x)$ 中作变量代换 $y=t/\varepsilon+\theta$，得到
$$
R_{\varepsilon,\theta}(x)
=\varepsilon\int_\theta^{\theta+x/\varepsilon} b(y)\,dy.
$$
由于 $a$ 有统一正下界，取倒数后仍满足引理 1.6 的有界、分段连续和周期性条件。对 $b$ 使用该引理，整周期加上余段的平均部分给出 $xm$，剩余部分正是 $E(x)$。又因为 $b$ 介于 $1/\Lambda$ 与 $1/\lambda$ 之间，它在单位周期上的平均值 $m$ 也在这两个数之间。所以 $|b(y)-m|\le D$，在长为 $r_x$ 的余段上积分即得误差界。

由命题 1.3 证明中的积分界，$R_{\varepsilon,\theta}(L)/L\ge 1/\Lambda$。利用定义 1.4 对两个倒数作差，有
$$
\bigl|A_{\varepsilon,\theta}(L)-A_*\bigr|
=\frac{|E(L)|/L}{\bigl(R_{\varepsilon,\theta}(L)/L\bigr)m}
\le \Lambda^2\,\frac{|E(L)|}{L}.
$$
代入余段估计便得结论。由于 $r_L<1$，误差界可以用与相位无关的 $\Lambda^2D\varepsilon/L$ 控制；若 $r_L=0$，误差恰为零。

若一周期由若干常值层组成，第 $i$ 层占周期的比例为 $p_i$，系数为 $c_i$，则 $m=\sum_i p_i/c_i$，所以 $A_*=(\sum_i p_i/c_i)^{-1}$。这就是以层长比例为权的调和平均。取倒数不是计算技巧：在同一个通量下，各层可以直接相加的是温降，而温降跟系数的倒数成正比。

## 1.4 匀质近似好在哪里，又会在哪里失效

等效系数控制的是端温与通量的关系。它还能预测杆内的温度，但整周期上的精确相等，并不意味着每一层里的温度斜率都相同。

**命题 1.8（温度与通量的极限）。** 设 $a$ 满足定义 1.1，固定 $L>0$ 和 $U_-,U_+\in\mathbb R$。对每个 $\varepsilon>0$ 和 $\theta\in\mathbb R$，记命题 1.3 的解为 $(u_{\varepsilon,\theta},q_{\varepsilon,\theta})$。令 $\Delta U=U_+-U_-$，并取定理 1.7 中的 $A_*$ 和 $D$，则
$$
u_*(x)=U_-+\Delta U\,\frac{x}{L},\qquad
q_*=-A_*\frac{\Delta U}{L}
$$
满足
$$
\max_{0\le x\le L}|u_{\varepsilon,\theta}(x)-u_*(x)|
\le \frac{2\Lambda D|\Delta U|}{L}\,\varepsilon.
$$
当 $\varepsilon\to0^+$ 时，温度对位置与相位一致收敛到 $u_*$，通量对相位一致收敛到 $q_*$。

**证明。** 用命题 1.3 的温度公式减去直线 $u_*$，再用定理 1.7 的分解，得到
$$
u_{\varepsilon,\theta}(x)-u_*(x)
=\Delta U\,\frac{E(x)-(x/L)E(L)}{R_{\varepsilon,\theta}(L)}.
$$
分子中两个余项的绝对值各不超过 $\varepsilon D$，分母至少为 $L/\Lambda$，故得温度估计。由定义 1.4，通量之差的绝对值等于 $|\Delta U|/L$ 乘以 $|A_{\varepsilon,\theta}(L)-A_*|$。定理 1.7 保证后者对相位一致趋于零。

**反例 1.9（边界余段不能总是舍去）。** 用例 1.5 的系数，此时 $m=5/8$。对任意非负整数 $N$ 和 $\varepsilon>0$，取 $L=(N+1/2)\varepsilon$。整周期部分在相位 $0$ 和 $1/2$ 下没有区别。最后半个周期却不同：相位为 $0$ 时它全落在系数为 $1$ 的层里，相位为 $1/2$ 时全落在系数为 $4$ 的层里。由定理 1.7 的余段公式，
$$
R_{\varepsilon,0}(L)=\frac58L+\frac{3}{16}\varepsilon,\qquad
R_{\varepsilon,1/2}(L)=\frac58L-\frac{3}{16}\varepsilon.
$$
因此前一个等效系数小于 $8/5$，后一个大于 $8/5$。即使整周期很多，余段也不能当作精确为零。特别地，取 $N=0$，观测区间随 $\varepsilon$ 一起缩短；两个等效系数分别始终是 $1$ 和 $4$。定理 1.7 保证的是 $\varepsilon/L\to0$ 时边界影响消失；仅有 $\varepsilon\to0$ 并不足够。

**反例 1.10（逐点为正不能代替统一正下界）。** 令 $a(y)=y$ 对 $0<y<1$ 成立，在整数点取值 $1$，再以 $1$ 为周期延拓。这个系数逐点为正且不超过 $1$，但在 $0$ 的右侧可以任意接近零。取 $L=\varepsilon=1$、$\theta=0$，要求 $u(0)=1$、$u(1)=0$。若仍按定义 1.2 要求连续温度和常通量，则在 $(0,1)$ 上有 $u'(x)=-q/x$。由中值定理，$u(x)+q\log x$ 在该开区间为常数。若 $q\ne0$，$u(x)$ 在 $x\to0^+$ 时无有限极限；若 $q=0$，$u$ 又必须为常数，无法接上两个不同端温。由此可见，去掉统一正下界后，连有限区间上的存在性也不能照搬。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（从一层中间起算）。** 在 $[0,1)$ 内，设 $a$ 在 $[0,1/3)$ 取 $2$，在 $[1/3,1)$ 取 $6$，并以 $1$ 为周期延拓。取 $\varepsilon=1$、$\theta=1/6$、$L=7/6$，两端温度分别为 $0$ 和 $1$。求通量、整段温度和有限区间的等效系数，并与一个周期的调和平均比较。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（层的次序与两种平均）。** 设一周期有 $k\ge1$ 层，第 $i$ 层的长度比例为 $p_i\ge0$，系数为 $c_i>0$，且 $\sum_{i=1}^k p_i=1$；零厚度层可以略去。证明：调换各层的次序不改变整周期的等效系数 $H$；$H$ 不超过算术平均 $M=\sum_{i=1}^k p_i c_i$。等号在什么条件下成立？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（补齐余段与选择相位）。** 在定理 1.7 的条件下，利用一个完整周期上 $b-m$ 的积分为零，证明 $|E(x)|\le\varepsilon D\min\{r_x,1-r_x\}$。再证明：对每个给定的 $L>0$ 和 $\varepsilon>0$，总能选到某个 $\theta\in[0,1]$，使 $A_{\varepsilon,\theta}(L)=A_*$，即使 $L/\varepsilon$ 不是整数。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（误差除以周期长度）。** 用例 1.5 的系数，固定 $L=1$、$\theta=0$。求 $\varepsilon\to0^+$ 时
$$
\frac{A_{\varepsilon,0}(1)-A_*}{\varepsilon}
$$
所有可能的子列极限。由此说明，定理 1.7 的误差一般不能改为 $o(\varepsilon)$，也就是不能保证误差除以 $\varepsilon$ 后趋于零。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（温度接近，斜率呢？）。** 用例 1.5 的系数和端温，固定 $L=1$、$\theta=0$，取 $\varepsilon=1/n$，其中 $n$ 是正整数。记所得温度为 $u_n$。求
$$
\max_{0\le x\le1}|u_n(x)-(1-x)|,\qquad
\int_0^1 |u_n'(x)+1|\,dx .
$$
在有限个分点处，导数可在积分中任意赋值。解释这两个结果为何不矛盾。

</div>
