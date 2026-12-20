# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 记 $H=\{\Theta=3/4\}$，$D$ 为至少亮一次的事件。给定亮灯率 $t$，按条件独立性，$D$ 的概率是 $1-(1-t)^2$。因此高、低亮灯率模块给这个报告的概率分别为 $15/16$ 和 $7/16$。由命题 1.3，两种模块的先验概率相等，归一化时可以约去共同的因子 $1/2$，得到
$$
\mathbb P(H\mid D)=\frac{15/16}{15/16+7/16}=\frac{15}{22}.
$$

记 $F$ 为恰亮一次的事件。恰亮一次包括两份互斥记录：先亮后不亮，或先不亮后亮。给定 $t$，总概率是 $2t(1-t)$，在 $t=1/4$ 和 $t=3/4$ 时都等于 $3/8$。于是 $\mathbb P(H\mid F)=1/2$。恰亮一次在两种模块下同样常见；至少亮一次还包括两次都亮，而这种结果在高亮灯率模块下更常见。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 给定 $\Theta=t$，$X$ 在 $(0,t)$ 上均匀。若 $t\le c$，整个区间都符合报告；若 $t>c$，只有长度为 $c$ 的部分符合。故报告的似然为
$$
L(t)=\mathbb P(X\le c\mid\Theta=t)=
\begin{cases}
1,&0<t\le c,\\
c/t,&c<t<1.
\end{cases}
$$
先验密度为一，报告的边际概率是
$$
Z=\int_0^c 1\,dt+\int_c^1 \frac{c}{t}\,dt
  =c\bigl(1+\log(1/c)\bigr).
$$
现在观测的是一个有正概率的报告事件。由命题 1.3，后验密度在 $(0,1)$ 上为 $L(t)/Z$，在区间外为零。因此
$$
\mathbb P(\Theta\le c\mid X\le c)=\frac{c}{Z}
=\frac{1}{1+\log(1/c)}.
$$
而在例题 1.4 所选的后验版本中，精确读数 $x=c$ 对应的密度只在 $t>c$ 时为正，该后验给 $\Theta\le c$ 的概率为零。只知读数不超过阈值，并不能排除比阈值更小的上限。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 给定 $t$，前四次中恰有三次成功的概率是 $\binom43 t^3(1-t)$。按先验密度 $t(1-t)^2/B(2,3)$ 积分，得到
$$
\mathbb P(S=3)=4\,\frac{B(5,4)}{B(2,3)}.
$$
展开被积函数可算出
$$
B(2,3)=\frac12-\frac23+\frac14=\frac1{12},
\qquad
B(5,4)=\frac15-\frac36+\frac37-\frac18=\frac1{280}.
$$
所以 $\mathbb P(S=3)=6/35$。

由命题 1.6，只记录总成功次数也可直接更新参数：三个成功使第一个参数成为 $2+3=5$，一个失败使第二个参数成为 $3+1=4$。后验密度在 $(0,1)$ 上为 $280t^4(1-t)^3$，在区间外为零。由命题 1.8，第五次成功的概率是 $5/(5+4)=5/9$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $\kappa=a+b$。先验均值为 $1/3$ 等价于 $a=\kappa/3$、$b=2\kappa/3$，其中 $\kappa>0$。由命题 1.8 和命题 1.9，
$$
r=\frac{\kappa/3+4}{\kappa+6}
 =\frac{\kappa}{\kappa+6}\frac13+
   \frac{6}{\kappa+6}\frac23.
$$
权重都严格为正，因此 $1/3<r<2/3$。反过来，对这个开区间里的任意 $r$，解上式得到唯一的
$$
\kappa=6\,\frac{2/3-r}{r-1/3}>0.
$$
它确定了唯一一对正参数 $a,b$，也确实给出所要求的 $r$。两个端点可以趋近，但不能由任何一对正的有限参数取到。取 $r=1/2$ 时，$\kappa=6$，所以先验为 $\operatorname{Beta}(2,4)$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $h=\alpha+\beta$。两个未来试验给定参数时有相同的成功率，所以对同一个后验取平均后，它们各自的成功概率都是 $\alpha/h$。由命题 1.8 取 $m=k=2$，再用引理 1.7 的比值公式两次，
$$
\mathbb P(Y_1=1,Y_2=1\mid D)
=\frac{B(\alpha+2,\beta)}{B(\alpha,\beta)}
=\frac{\alpha}{h}\frac{\alpha+1}{h+1}.
$$
这比单次概率的乘积 $(\alpha/h)^2$ 多
$$
\frac{\alpha(\alpha+1)}{h(h+1)}-\frac{\alpha^2}{h^2}
=\frac{\alpha\beta}{h^2(h+1)}>0.
$$
因此，给定旧数据后，两次未来结果不独立。模型中的独立性是给定参数后的独立性；只给定旧数据时，两次试验仍共用一个未知参数。

若已知第一次成功，按条件概率定义，用两次都成功的概率除以第一次成功的概率，得到
$$
\mathbb P(Y_2=1\mid D,Y_1=1)=\frac{\alpha+1}{h+1}.
$$
这也正是把第一次成功计入记录后，用新后验 $\operatorname{Beta}(\alpha+1,\beta)$ 作出的预测。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 给定参数后，后续窗口的似然不因先前窗口的记录而改变，所以可以用命题 2.4 逐窗更新。每一步把本窗计数加到形状上，把 $1$ 加到率上：
$$
\operatorname{Gamma}(2,3)
\ \longrightarrow\ \operatorname{Gamma}(4,4)
\ \longrightarrow\ \operatorname{Gamma}(4,5)
\ \longrightarrow\ \operatorname{Gamma}(5,6).
$$
一次更新用 $n=3$、$s=2+0+1=3$，也得到 $\operatorname{Gamma}(5,6)$。由命题 2.8，
$$
q_0=\left(\frac67\right)^5,\qquad
q_1=\frac57q_0,\qquad
q_2=\frac{6}{2\cdot7}q_1=\frac{15}{49}\left(\frac67\right)^5.
$$
漏记中间的 $0$ 不改总计数，却把窗口数从 $3$ 减为 $2$。此时后验是 $\operatorname{Gamma}(5,5)$，只少加了一单位的率。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由定义 2.3，尺度为 $2$ 就是率为 $1/2$。两窗全零给出 $n=2$、$s=0$，所以由命题 2.4，后验形状 $A=1/2$，后验率 $B=1/2+2=5/2$。所求后验尺度为 $1/B=2/5$。由命题 2.8，
$$
q_0=\left(\frac{5/2}{5/2+1}\right)^{1/2}=\sqrt{\frac57},
\qquad
\frac{q_1}{q_0}=\frac{1/2}{5/2+1}=\frac17.
$$
若误用先验率 $2$，则会得到后验率 $4$，从而算出 $q_0=\sqrt{4/5}$。错误发生在更新之前：题给尺度 $2$ 对应的指数因子是 $e^{-\lambda/2}$，不是 $e^{-2\lambda}$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 令 $t=(A-1)/B$。由命题 2.8，每个 $q_k$ 都为正，且
$$
\frac{q_{k+1}}{q_k}-1
=\frac{A-1-B(k+1)}{(k+1)(B+1)}
=\frac{B\bigl(t-(k+1)\bigr)}{(k+1)(B+1)}.
$$
因此，$k+1$ 小于、等于或大于 $t$，分别对应从 $q_k$ 到 $q_{k+1}$ 的上升、持平或下降。

- 若 $t<1$，则每一步都下降，唯一的最大项在 $k=0$。
- 若 $t$ 是正整数 $j$，则 $q_{j-1}=q_j$；在这两项之前严格上升，此后严格下降。最大项在 $k=j-1$ 和 $k=j$，其中 $j=1$ 时从第零项开始就出现并列。
- 若 $t>1$ 且不是整数，令 $j=\lfloor t\rfloor$。从 $q_0$ 到 $q_j$ 的每一步都上升，从 $q_j$ 开始的每一步都下降，故唯一的最大项在 $k=j$。

取 $(A,B)=(5,2)$，得到 $t=2$，最大项在 $k=1,2$。取 $(A,B)=(6,2)$，得到 $t=5/2$，最大项只在 $k=2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 对 $h>0$，把给定参数时的 Poisson 概率对后验密度积分。由于 $A+k>0$、$B+h>0$，引理 2.2 给出
$$
\begin{aligned}
q_k^{(h)}
&=\frac{B^A h^k}{\Gamma(A)k!}
  \int_0^\infty \lambda^{A+k-1}e^{-(B+h)\lambda}\,d\lambda\\
&=\frac{\Gamma(A+k)}{\Gamma(A)k!}
  \left(\frac{B}{B+h}\right)^A
  \left(\frac{h}{B+h}\right)^k .
\end{aligned}
$$
各项都为正。再用引理 2.2 的递推式，相除得
$$
\frac{q_{k+1}^{(h)}}{q_k^{(h)}}=\frac{A+k}{k+1}\frac{h}{B+h}.
$$
令 $h=1$，两式分别回到式 (2.2) 和命题 2.8 的比值。令 $h=0$ 时，直接用定义 2.1：每个参数下的条件分布都是 $\operatorname{Poisson}(0)$，所以 $q_0^{(0)}=1$，其余各项为 $0$。这时只有 $q_1^{(0)}/q_0^{(0)}=0$ 有定义，从 $q_2^{(0)}/q_1^{(0)}$ 起，分母都是 $0$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由命题 2.8，
$$
q_0=\left(1+\frac1B\right)^{-mB}
=\exp\left(-mB\log\left(1+\frac1B\right)\right).
$$
对任意 $u>0$，在 $[0,u]$ 上积分 $1/(1+v)$，得到
$$
\frac{u}{1+u}\le \log(1+u)<u.
$$
右边严格不等号成立，是因为被积函数在 $v>0$ 时严格小于 $1$。取 $u=1/B$，得到
$$
\frac{B}{B+1}\le B\log\left(1+\frac1B\right)<1.
$$
右边的不等式说明 $q_0>e^{-m}$；两端的界又说明 $B\to\infty$ 时 $q_0\to e^{-m}$。

对每个固定的非负整数 $j$，命题 2.8 给出
$$
\frac{q_{j+1}}{q_j}
=\frac{mB+j}{(j+1)(B+1)}
\ \longrightarrow\ \frac{m}{j+1}.
$$
对固定的 $k\ge 1$，把 $q_k$ 写成 $q_0$ 乘上从 $j=0$ 到 $j=k-1$ 的有限个比值。逐因子取极限可得 $q_k\to e^{-m}m^k/k!$。加上已证的 $k=0$ 情形，这正是定义 2.1 中 $\operatorname{Poisson}(m)$ 的各项概率。

</div>
