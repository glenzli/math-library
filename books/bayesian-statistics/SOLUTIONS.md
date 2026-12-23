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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 先验精度为 $1/9$，旧读数精度分别为 $1/4,1$。按式 (3.1)，
$$
r_{\mathrm p}=\frac19+\frac14+1=\frac{49}{36},\qquad
r_{\mathrm p}m_{\mathrm p}=0+\frac24+5=\frac{11}{2}.
$$
均值后验是 $\mathcal N(198/49,36/49)$。未来两条读数各有独立误差，但仍共享 $M$，所以式 (3.4) 给出的非对角协方差是 $36/49$。对平均值取式 (3.5) 中的 $(a_1,a_2)=(1/2,1/2)$，得到 $\mathcal N(198/49,\,36/49+5/4)=\mathcal N(198/49,389/196)$。对差取 $(1,-1)$，均值与后验均值的贡献都抵消，得到 $\mathcal N(0,5)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 方差倒数都是正数，故由式 (3.3)
$$
(1/v_0+n/v_{\mathrm{obs}})^{-1}\le b
\quad\Longleftrightarrow\quad
n\ge v_{\mathrm{obs}}(1/b-1/v_0).
$$
最小非负整数为 $\max\{0,\lceil v_{\mathrm{obs}}(1/b-1/v_0)\rceil\}$。若 $b\ge v_0$，空记录已经达到标准；否则按上式向上取整。代入数值，右边为 $27/4$，所以需至少七条读数。此时均值后验方差为 $36/37$；若只有六条，则为 $12/11>1$。

下一次读数的方差是 $9+(1/4+n/9)^{-1}$。任何有限的 $n$ 都使第二项严格为正，只在 $n\to\infty$ 时趋近 $0$。增加旧数据可以使预测方差逼近 $9$，不能使它小于或等于 $9$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 边际上第一条读数为先验均值变量加独立 $\mathcal N(0,1)$ 误差，因此是 $\mathcal N(0,2)$。按式 (3.1)，在 $x_1=1$ 后，后验为 $\mathcal N(1/2,1/2)$；所以式 (3.5) 给出第二次读数的预测分布 $\mathcal N(1/2,3/2)$。联合边际密度的链式乘积给出
$$
d(1,2)=\phi(1;0,2)\phi(2;1/2,3/2)
=\frac{e^{-1/4}e^{-(3/2)^2/3}}{\sqrt{4\pi}\sqrt{3\pi}}
=\frac{e^{-1}}{2\pi\sqrt3}.
$$
逆序时先处理 $x_2=2$，它有边际密度 $\phi(2;0,2)=e^{-1}/\sqrt{4\pi}$。这时均值后验为 $\mathcal N(1,1/2)$，$x_1=1$ 恰好落在预测分布 $\mathcal N(1,3/2)$ 的中心，其密度是 $1/\sqrt{3\pi}$，乘积相同。两条读数之后总精度是 $3$，精度乘均值为 $1+2=3$，后验为 $\mathcal N(1,1/3)$。这里 $d(1,2)>0$ 是一个密度值；读数向量有联合密度，单点事件 $\{X=(1,2)\}$ 的概率是零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 两张表的内容在模型中都是同一随机变量 $X$，所以观测表格有序对 $(X,X)$ 恰与观测 $X$ 提供同样的信息。先验与一次真实读数的精度均为 $1/2$。按式 (3.1)，正确的后验精度与均值分别为 $1$ 和 $(1/2+5/2)/1=3$，后验是 $\mathcal N(3,1)$。

若误把两个密度因子乘入，精度会变成 $3/2$，精度乘均值变成 $1/2+5/2+5/2=11/2$，误算后验为 $\mathcal N(11/3,2/3)$。对将来一次给定 $M$ 后独立于过去的真实读数，按原模型应得到 $\mathcal N(3,3)$；误算则给出 $\mathcal N(11/3,8/3)$。把副本多算一次既拉动了中心，也虚假地缩小了方差。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 把读数拆成 $\overline X=M+B+\overline E$ 和残差向量 $R=(X_i-\overline X)_i=(E_i-\overline E)_i$。这个拆分不丢失信息，因为 $X_i=\overline X+R_i$。取正交变换的第一行是 $(1,\ldots,1)/\sqrt n$；其他行在它的正交补上，从而把 $E=(E_1,\ldots,E_n)$ 变成第一坐标 $\sqrt n\,\overline E$ 和其余坐标。$E$ 的联合密度只依赖 $\sum_i E_i^2$，正交变换保持这一量和体积，故变换后的联合密度仍是 $n$ 个 $\mathcal N(0,s^2)$ 密度的乘积。于是 $\overline E$ 与其余坐标独立，而 $R$ 由其余坐标决定。$n=1$ 时残差恒为零，同样成立。

$M,B$ 又独立于整个误差向量，因此 $R$ 独立于 $(M,\overline X)$。按条件分布的定义，给定 $(\overline X,R)$ 的 $M$ 后验等于只给定 $\overline X$ 的后验：对两个变量上的矩形事件，联合概率可以把 $R$ 的概率单独乘出，再用 $\overline X$ 的后验；矩形生成乘积事件，便验证了这个后验版本。给定 $M=t$，$\overline X$ 是 $\mathcal N(t,b+s^2/n)$。把它作为一个新读数用命题 3.2，得到方差
$$
\left(\frac1{v_0}+\frac1{b+s^2/n}\right)^{-1}
 \longrightarrow \frac{v_0 b}{v_0+b}>0.
$$
错误的独立模型却会给出 $(1/v_0+n/(b+s^2))^{-1}\to0$。在正确模型里，平均很多次只能压低独立误差 $\overline E$；共用偏差 $B$ 不会被平均掉。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 样本数为 $3$，$\overline x=2$，$S_x=9+0+9=18$。由式 (4.3)，
$$
\kappa_{\mathrm p}=5,\qquad m_{\mathrm p}=\frac65,\qquad
\alpha_{\mathrm p}=3,\qquad
\beta_{\mathrm p}=1+\frac12\left(18+\frac65\cdot4\right)=\frac{62}{5}.
$$
按式 (4.8)，单次未来读数的系数为 $c=6/5$。自由度为 $6$，尺度平方为 $c\beta_{\mathrm p}/\alpha_{\mathrm p}=124/25$，所以预测为 $\operatorname{Student}_{6}(6/5,124/25)$。由引理 4.5，它的均值为 $6/5$，方差为 $c\beta_{\mathrm p}/(\alpha_{\mathrm p}-1)=186/25$，不是 $124/25$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 两份记录均有 $\overline x=2$、$n=2$，所以 $m_{\mathrm p}=1$、$\kappa_{\mathrm p}=4$、$\alpha_{\mathrm p}=2$。前一份记录的 $S_x=8$，后一份为 $0$。式 (4.3) 给出 $\beta_{\mathrm p}=2+(S_x+4)/2$，分别为 $8$、$4$。取 $c=1+1/4=5/4$，由式 (4.8) 得到前者的预测 $\operatorname{Student}_{4}(1,5)$，后者为 $\operatorname{Student}_{4}(1,5/2)$。它们的预测方差分别为 $10$、$5$。

式 (4.4) 中会随这两份记录变化的只有 $\beta_{\mathrm p}^{-\alpha_{\mathrm p}}$，故
$$
\frac{d(0,4)}{d(2,2)}=\left(\frac4{8}\right)^2=\frac14 .
$$
两份记录都是单点事件，点概率均为零。此比值比较的是各记录附近的小区域的平均密度：由于边际密度连续且严格为正，两个等面积正方形分别以这两组读数为中心并收缩时，它们的概率之比趋向上述密度比。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 在单条数据时 $n=1$、$\overline x=z$、$S_x=0$，式 (4.3) 化为
$$
\kappa^+=\kappa+1,\quad
m^+=m+\frac{z-m}{\kappa+1},\quad
\alpha^+=\alpha+\frac12,\quad
\beta^+=\beta+\frac{\kappa}{2(\kappa+1)}(z-m)^2.
$$
每一步都乘入一个 $\phi(z;t,v)$ 因子再除以一个正有限的、与 $t,v$ 无关的常数。只有旧记录与新记录给定 $(M,V)$ 后独立，才可用这一因子。若前 $j$ 条已给出按各因子之积归一化的后验，则下一步的归一化会消掉前一步的常数，恰给前 $j+1$ 条的似然乘先验再归一化。由归纳法，最后的后验与批量结果相同。

从 $\operatorname{NIG}(0,1,1,1)$ 开始，处理 $-1$ 后为 $(-1/2,2,3/2,5/4)$。接下来 $z=3$，位置更新为 $2/3$，而 $\beta$ 增加 $(1/3)(7/2)^2=49/12$，得最后参数 $(2/3,3,2,16/3)$。直接计算两点的 $\overline x=1$、$S_x=8$，式 (4.3) 给出 $\beta_{\mathrm p}=1+(8+2/3)/2=16/3$，其余参数也一致。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 两个对比的系数和都是零，消掉了 $M$；系数向量彼此正交且范数为一。这意味着给定 $(M,V)=(t,v)$ 和旧记录时，$(U_1,U_2)$ 是中心联合正态，二者方差均为 $v$，协方差为零。高斯的联合矩母函数因零交叉项分成两个边际矩母函数，所以它们此时独立。联合条件分布完全不依赖 $t$，给定 $V$ 和旧记录后仍然独立。

按引理 4.5，两个边际均为 $\operatorname{Student}_{6}(0,2/3)$。给定 $V=v$，乘积 $U_1U_2$ 的期望等于两个零均值之积，所以 $\operatorname{Cov}(U_1,U_2)=0$。又因为给定 $V$ 后的两个平方条件均值均为 $V$，由同一条件独立性有 $\mathbb E[U_1^2U_2^2]=\mathbb E[V^2]$。由式 (4.2)，$\mathbb E[V]=2/(3-1)=1$，$\mathbb E[V^2]=2^2/((3-1)(3-2))=2$。因此
$$
\operatorname{Cov}(U_1^2,U_2^2)=2-1^2=1.
$$
若 $U_1,U_2$ 独立，它们的平方也应独立，协方差应为零。这里两个对比消掉了同一个均值，却没有消掉同一个随机方差。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 由于 $\sum_i(x_i-t)^2=S_x+n(t-\overline x)^2$，乘积相对于 $dt\,dv$ 的未归一化密度正比于
$$
v^{-n/2-1}\exp\!\left[-\frac{S_x+n(t-\overline x)^2}{2v}\right]
\qquad(t\in\mathbb R,\ v>0).
$$
非负性允许用 Tonelli 定理先对 $t$ 积分。正态积分给出的因子是 $\sqrt{2\pi v/n}$，所以方差方向的积分有限性等价于
$$
\int_0^\infty v^{-(n+1)/2} e^{-S_x/(2v)}\,dv<\infty.
$$
在 $+\infty$，指数趋于一，须有 $(n+1)/2>1$，即 $n\ge2$；此时若 $S_x=0$，积分在零端发散。若 $S_x>0$，令 $u=S_x/(2v)$ 后由引理 2.2 得到正有限的积分。于是所述条件既必要又充分。在该条件下，$V$ 的后验为 $\operatorname{InvGamma}((n-1)/2,S_x/2)$，且给定 $V=v$ 时均值后验为 $\mathcal N(\overline x,v/n)$，后者由归一化 $t$ 的平方项得到。

对 $x=(0,2)$，$\overline x=1$、$S_x=2$，方差后验是 $\operatorname{InvGamma}(1/2,1)$。未来单次读数给定 $V=v$ 和旧记录时为 $\mathcal N(1,3v/2)$，因为它的测量误差在给定参数时独立于旧数据。引理 4.5 得 $\operatorname{Student}_{1}(1,3)$，其中 $1$ 是对称中心，不是存在的期望；其一阶绝对矩与二阶中心矩都发散，预测既无均值也无有限方差。后验可归一化并不保证预测具有这些矩。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

共同中心已确定，直接使用命题 5.2 的给定中心公式。第一组的本组权重是 $4/(4+1)=4/5$，后验均值为 $(4/5)5=4$，方差为 $4\cdot1/(4+1)=4/5$。第二组的本组权重是 $4/(4+4)=1/2$，后验均值是 $-3/2$，方差为 $4\cdot4/(4+4)=2$。第二组的样本均值只保留了离共同中心的一半距离；第一组则保留了五分之四。相对收缩较强的是组内平均误差更大的第二组，而不是看哪组的绝对读数更大。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

每组给共同中心的精度是 $1/(2+1)=1/3$，先验精度为 $1/2$。总精度 $3/2$，故
$$
V=\frac23,\qquad m=\frac23\left(\frac{0+3+6}{3}\right)=2,\qquad M\mid z\sim\mathcal N(2,2/3).
$$
给定 $M,z$ 后，两个组均值独立，具有同样的本组权重 $2/3$ 与条件方差 $2/3$。因此它们的差在条件下为 $\mathcal N((2/3)(6-0),\,2/3+2/3)=\mathcal N(4,4/3)$。这个条件分布不依赖 $M$，从而也是边际后验。两组共同中心项的系数相同，在差中消掉了；若把两个边际方差直接相加，会重复计入这部分共同不确定性。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

例 5.3 中第二组的后验均值为 $128/125$，且 $w_2=1/5,r_2=4/5,V=4/5$。命题 5.2 给出该组真实均值的后验方差
$$
\frac45+\left(\frac45\right)^2\frac45=\frac{164}{125}.
$$
对一次新读数，再加误差方差 $1$，所以预测分布为 $\mathcal N(128/125,289/125)$。若来自新组，按命题 5.4，均值为 $m=32/25$，方差为 $\tau^2+V+s^2=1+4/5+1=14/5$，预测分布为 $\mathcal N(32/25,14/5)$。比较相同覆盖概率的正态预测区间时，应先用各自的预测方差取平方根，再乘同一个正态分位点；旧组后验均值的方差和单次测量误差的方差都不能独自决定宽度。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

给定固定的 $\theta$，估计的偏差为 $(1-w)(\mu-\theta)$、方差为 $w^2v$，故
$$
\operatorname{MSE}_\theta(\widehat\theta_w)=w^2v+(1-w)^2(\theta-\mu)^2.
$$
原均值 $Z$ 的均方误差为 $v$。当 $w<1$ 时，移项并除以 $(1-w)^2>0$，得到改进条件
$$
(\theta-\mu)^2\le v\frac{1+w}{1-w}.
$$
所以对距共同中心很远的真实组均值，收缩未必改进这个固定参数处的误差。

对 $\Theta\sim\mathcal N(\mu,\tau^2)$ 取先验平均后，风险变成 $w^2v+(1-w)^2\tau^2$。它是严格凸二次式，导数为 $2w(v+\tau^2)-2\tau^2$，故最优权重为 $\tau^2/(v+\tau^2)$，包括 $\tau^2=0$ 时的端点 $w=0$。这不是对每个固定 $\theta$ 的最优性，而是在给定先验下的平均最优性。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

若 $\tau^2=0$，每个 $w_j=r_j=0$，各 $\Theta_j$ 都等于同一个 $M$。记
$$
V_c=\left(V_0^{-1}+\sum_j1/v_j\right)^{-1},\qquad
m_c=V_c\left(m_0/V_0+\sum_j z_j/v_j\right).
$$
每组的后验均值均为 $m_c$，方差均为 $V_c$，不同组的协方差也为 $V_c$。它们共享的正是同一个待估中心的不确定性，并不是各自独立但方差碰巧相同。

若令 $\tau^2\to\infty$，则 $w_j\to1$、$r_j\to v_j$，且 $V\le V_0$，$m$ 是固定数据与先验中心的凸组合所以有界。代回命题 5.2，组 $j$ 的后验均值趋于 $z_j$、方差趋于 $v_j$、各不相同组之间的协方差趋于零。$M$ 仍有先验不确定性（它的后验方差趋于 $V_0$），但各已有组不再继承它。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解**

两种观测的平均值均为零，差分别为 $D=2$ 和 $D=4$。代入例 6.3 的公式，$T=3$ 对 $T=0$ 的赔率分别为 $e^{3/4}/\sqrt8$ 和 $e^3/\sqrt8$。第一种小于一，因为 $\log 2=\int_1^2u^{-1}\,du>1/2$，所以 $(1/2)\log8=(3/2)\log2>3/4$；第二种大于一，因为 $\log2<1$，故 $(1/2)\log8<3$。前者更支持共同均值没有组间差异，后者更支持较大的组间方差。这是在两点先验内部比较，而不是宣称真方差一定等于获支持的那个点。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解**

两组样本平均为零且先验中心为零，所以无论 $t=0$ 或 $t=3$，$m_t=0$。在 $t=0$ 时，$A=1+2/1=3$，各组真实均值就是 $M$，故 $\Theta_1$ 的条件后验均值为 $0$、方差为 $1/3$。在 $t=3$ 时，$A=1+2/4=3/2$，$w_1=3/4$、$r_1=3/4$，条件均值为 $(3/4)2=3/2$，条件方差为
$$
\frac34+\left(\frac14\right)^2\frac23=\frac{19}{24}.
$$
因此混合后的均值为 $(3/2)\rho$，方差为
$$
(1-\rho)\frac13+\rho\frac{19}{24}
+\rho(1-\rho)\left(\frac32\right)^2 .
$$
最后一项是两个不同收缩模型给出的条件均值的后验方差。在本例 $\rho=(e^3/\sqrt8)/(1+e^3/\sqrt8)$，它严格介于零与一，故额外项严格为正。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解**

两份记录的 $D$ 都是 $4$，平均值分别为 $0$ 和 $2$。由例 6.3 的赔率，固定 $D$ 的情况下只换了 $\exp(\bar z^2/6)$，故第二份的赔率是第一份乘 $e^{4/6}=e^{2/3}$。若只用 $D$，便比较 $\mathcal N(0,2)$ 与 $\mathcal N(0,8)$ 在 $D=4$ 的密度，比值是 $(1/2)e^3$，两份记录给出完全相同的赔率。利用全部观测时，共同中心有固定先验方差，平均值距其中心多远也提供关于组间尺度的信息。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解**

给定 $t$，将 $Z$ 写成三项之和：$M$、相对该 $M$ 的一项组偏移，以及一项测量均值误差。后二项分别是独立、均值为零、方差为 $t,v$ 的正态，并独立于 $M$。因而 $Z\mid t\sim\mathcal N(m_0,V_0+t+v)$。令 $s=V_0+t+v$、$d=z-m_0$。忽略常数的对数边际似然为 $-\frac12\log s-d^2/(2s)$，对 $t$ 的导数是 $(d^2-s)/(2s^2)$。若 $d^2>V_0+v$，导数从正变负，最大点为 $t=d^2-V_0-v$；否则在 $t\ge0$ 的区间上从零点开始非增，最大点取 $t=0$。统一写成 $\max(0,(z-m_0)^2-V_0-v)$。这只是边际似然最大化结果，还没有乘上任一 $T$ 的先验密度。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解**

第一种先验的 $T$ 密度是 $1/4$（$0<t<4$）；第二种因为 $\Pr(T\le t)=\Pr(\tau\le\sqrt t)=\sqrt t/2$，密度是 $1/(4\sqrt t)$（$0<t<4$），两者在其他点的密度取零即可。后者在零附近无界，但
$\int_0^4(4\sqrt t)^{-1}\,dt=1$，所以仍是正规分布，并没有零点质量。

以第一种先验的后验为 $Q$。第二种后验是把 $Q$ 按 $r(t)=1/\sqrt t$ 再赋权并归一得到的。令 $A=\{T\le1\}$、$p=Q(A)$，由 $L(t;z)>0$ 知 $0<p<1$。在 $A$ 中，除单点外有 $r(t)>1$；在 $A^c$ 中有 $r(t)<1$。记 $\bar r_A,\bar r_{A^c}$ 分别为这两处的条件均值，则 $\bar r_A>\bar r_{A^c}>0$，且由命题 6.2 的有界似然及 $r$ 的可积性可知二者有限。于是第二种后验给 $A$ 的概率为
$$
\frac{p\bar r_A}{p\bar r_A+(1-p)\bar r_{A^c}}>p.
$$
所以用标准差作为均匀的坐标，相比用方差作为均匀坐标，在本例中系统性地赋给了小组间方差更高的后验概率。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 在 $H_1$ 下，有序记录的概率为
$\int_0^1 p^3(1-p)\,dp=1/4-1/5=1/20$。$H_0$ 给同一记录概率 $(1/2)^4=1/16$，所以 $B_{10}=4/5$。只观察成功次数时，第四次失败可以出现在四个位置中的任一个，且模型内这四份记录都同概率。两边都乘 $4$，得 $m_1(s=3)=1/5,\ m_0(s=3)=1/4$，相除仍为 $4/5$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 用 Beta 后验预测，先验 $\operatorname{Beta}(2,2)$ 时，记录 $(1,1,0)$ 的逐条概率为 $1/2,3/5,2/6$，积 $1/10$。先验 $\operatorname{Beta}(1,1)$ 时各为 $1/2,2/3,1/4$，积 $1/12$，故所求因子为 $6/5$。改成 $(0,1,1)$ 后，两个模型的预测概率分别为 $1/2,2/5,3/6$ 与 $1/2,1/3,2/4$，总积仍分别为 $1/10,1/12$。逐条概率改了，模型对整份有序数据的边际质量没有改，这是这里的交换对称性。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 三次成功在 $H_1$ 下的概率为 $\int_0^1 p^3\,dp=1/4$，在 $H_0$ 下为 $1/8$，所以 $B_{10}=2$。先验赔率为 $1/3$，乘以 $2$ 得后验赔率 $2/3$，故 $H_1$ 的后验概率为 $2/5$。$H_1$ 内的参数后验为 $\operatorname{Beta}(4,1)$，预测成功率 $4/5$；$H_0$ 内仍为 $1/2$。模型平均为
$$
(3/5)(1/2)+(2/5)(4/5)=31/50 .
$$
它不是两个模型概率的算术平均，因为后验模型权重并不相同。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 前两次成功后的证据倍率为 $(1/3)/(1/4)=4/3$，而初始赔率为 $1$，所以当前赔率也是 $4/3$。在 $H_1$ 下对应的参数后验为 $\operatorname{Beta}(3,1)$，第三次成功的预测概率为 $3/4$；在 $H_0$ 下为 $1/2$。第三次更新赔率乘 $3/2$，得 $2$。全部三次一起算出的倍率也是 $(1/4)/(1/8)=2$，但若再乘已有赔率 $4/3$，就会错误地得 $8/3$。二者差在前两次的证据是否被使用了两遍。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 写 $\varphi$ 为标准正态密度，$\Phi$ 为其分布函数。$H_1$ 给 $y=0$ 的密度
$$
\frac1{2L}\int_{-L}^L\varphi(-\theta)\,d\theta
=\frac{2\Phi(L)-1}{2L},
$$
而 $H_0$ 的密度为 $\varphi(0)=1/\sqrt{2\pi}$。所以倍率为 $\sqrt{2\pi}[2\Phi(L)-1]/(2L)$，介于零与 $\sqrt{2\pi}/(2L)$ 之间，趋向零。尽管每个有限 $L$ 的先验都正规，放宽先验会把备择模型的预测质量分到更远处；不能把这族概率先验直接替成没有总质量的“均匀于全直线”。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 由 (8.2)，$B_{10}=e^{3/2}/2$。两模型等权时，$H_1$ 的后验概率为 $B_{10}/(1+B_{10})=e^{3/2}/(2+e^{3/2})$。若 $w_1=1/5$，先验赔率为 $1/4$，后验赔率为 $e^{3/2}/8\approx0.560<1$。同一个证据倍率在两份不同模型先验下可以给不同的后验选择。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 对数倍率的导数为
$$
\frac{d}{d\kappa}\log B_{10}
=-\frac1{2(1+\kappa)}+\frac{z^2}{2(1+\kappa)^2}
=\frac{z^2-1-\kappa}{2(1+\kappa)^2}.
$$
若 $z^2\le1$，在正半轴上严格递减，故上确界是 $\kappa\downarrow0$ 时的 $1$，不在正的 $\kappa$ 处达到。若 $z^2>1$，在 $\kappa=z^2-1$ 由增转减，最大值为 $e^{(z^2-1)/2}/|z|$。在看到同一份数据后挑宽度，所得数值是事后最大化的倍率，不是某个事先固定的 $H_1$ 的先验预测比。若要把宽度不确定性纳入模型，可以事先给它正规先验再积分，不等于取最大值。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 若 $\tau$ 固定，$\kappa=n\tau^2/\sigma^2\to\infty$，指数项趋于 $e^{z_*^2/2}$，归一化因子趋于零，故 $B_{10}\to0$。若 $\tau_n=c\sigma/\sqrt n$，则每个 $n$ 都有 $\kappa=c^2$，所以倍率一直等于
$$
(1+c^2)^{-1/2}\exp\!\left(\frac{c^2z_*^2}{2(1+c^2)}\right)
$$
并趋于这一正数。这里 $z$ 和 $H_0$ 保持不变，改变的是替代模型的先验尺度；第二种方案令该尺度和标准误一起缩小。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 对 (8.2) 取对数并把指数系数改写为 $1-1/(1+cn)$：
$$
\log B_{10}
=-\tfrac12\log(1+cn)+\tfrac12 z_n^2-\frac{z_n^2}{2(1+cn)} .
$$
前项是 $-(\log n+\log c+o(1))/2$，最后一项趋于零，因为 $z_n^2=O(\log n)$。所以 $\log B_{10}\to(C-\log c)/2$，倍率趋于 $\exp(C/2)/\sqrt c$，在 $C=\log c$ 时此极限为 $1$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 此时 $z=\kappa=1$，故 $B=B_{10}=e^{1/4}/\sqrt2$。模型先验赔率为 $1/3$，故后验权重 $\omega=\Pr(H_1\mid y)=B/(3+B)$。由 (8.4)，$H_1$ 内的均值和方差都为 $1/2$；$H_0$ 则是零处的点质量。于是整体后验均值和方差分别为
$$
\frac{\omega}{2},\qquad \frac{\omega}{2}+\frac{\omega(1-\omega)}{4}.
$$
方差后面一项来自两个模型的后验均值相差 $1/2$，前一项是各模型内部方差的加权平均。只用 $1/2$ 作为整个后验方差会忽略模型权重与这项均值差。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** （一）$r=(1+1/2)^{-1}=2/3$，两组条件均值是 $2/3,-2/3$，所以分别服从 $N(2/3,2/3)$、$N(-2/3,2/3)$，条件独立。（二）$s=(1+2/2)^{-1}=1/2$，线性项是 $(1-2)/2=-1/2$，故 $M\mid\theta,t,z\sim N(-1/4,1/2)$。（三）形状为 $2+2/2=3$，参数 $b$ 更新为 $1+(1^2+(-2)^2)/2=7/2$，故是 $\mathrm{IG}(3,7/2)$。三问指定的条件状态不同，不应把第二问算出的条件均值拿到第三问替换给定的 $m=0$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 记 $\gamma=\rho^2=9/25$，所以相邻的相关系数是 $9/25$。平稳方差为 $1$，相隔 $j$ 步的协方差为 $\gamma^j$，于是
$$
N\operatorname{Var}\!\left(\frac1N\sum_{k=1}^N X_k\right)
=1+2\sum_{j=1}^{N-1}(1-j/N)\gamma^j.
$$
因 $\sum_{j\ge1}\gamma^j$ 收敛，可先截断尾和再让 $N\to\infty$，极限是 $(1+\gamma)/(1-\gamma)=17/8$。若把 $N$ 次输出误当独立样本，这个量会算成 $1$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $X$ 的自回归系数为 $1/4$，创新方差为 $15/16$。展开独立和可得 $X_k\sim N(2\cdot4^{-k},1-16^{-k})$，所以 $k=2$ 时的均值为 $1/8$、方差为 $255/256$。第一轮时均值是 $1/2$，方差是 $15/16$，它不是目标边缘 $N(0,1)$。所有更新都保留平稳分布与固定起点第一轮就平稳，并不矛盾。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 给定 $T=t$ 和数据，用第五章的解析式先抽 $M\mid t,z\sim N(m_t,V_t)$，再给定这个新抽到的 $M$，独立抽 $\Theta_j\mid M,t,z$。第一步边缘分布正确，第二步条件分布正确，乘积即为 $(M,\Theta)\mid t,z$ 的联合后验。两步中的随机数都重新独立生成，则每次重复得到相互独立的联合样本。若 $T$ 未知，后验应将这族条件分布按 $T\mid z$ 混合；只放一个任意的 $t$ 会漏掉组间方差不确定性。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** $\mathbb E[Y_{k+1}\mid X_k,Y_k]=\rho X_k$，且 $X_k$ 平稳方差为 $1$，所以 $\operatorname{Cov}(X_k,Y_{k+1})=\rho$。同理 $\mathbb E[X_{k+1}\mid X_k,Y_k]=\rho^2X_k$，而平稳时 $\operatorname{Cov}(Y_k,X_k)=\rho$，故 $\operatorname{Cov}(Y_k,X_{k+1})=\rho^3$。若整个二维链可逆，则平稳的相邻状态对交换后同分布，从而这两个协方差必相等。给定假设下 $\rho\ne\rho^3$，所以此固定顺序的链总体不可逆，不过仍保持后验不变。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 两组的边际协方差为 $(t+1)I_2+\mathbf1\mathbf1^\top$，沿单位方向 $(1,-1)/\sqrt2,(1,1)/\sqrt2$ 的特征值分别为 $t+1,t+3$。观测 $z$ 在这两个方向的坐标为 $2\sqrt2,0$，所以正态密度等于 $\exp[-4/(t+1)]/[2\pi\sqrt{(t+1)(t+3)}]$。于是 $L(3)/L(1)=e/\sqrt3$，从 $1$ 到 $3$ 的接受概率为 $1$，从 $3$ 到 $1$ 为 $\sqrt3/e$。从 $1$ 到 $3$ 的平稳流量密度是 $\pi(1)g(3)$，而反向为 $\pi(3)g(1)L(1)/L(3)=\pi(1)g(3)$，所以方向不同的接受率并未破坏平衡。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** $U$ 的正确密度是 $e^u\mathbf 1_{\{u<0\}}$。建议密度在 $u,u'$ 间对称，所以从 $\log(1/2)$ 到 $\log(1/4)$ 的接受率是 $e^{u'-u}=1/2$；反向比值为 $2$，必接受。遗漏 Jacobian 等同于想在负半轴上用常数目标密度，两个方向都错误地必接受；那种常数密度还不能归一化。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 正规先验下的积分 $Z=\int Lg$ 至少是 $1/5$，可取全局 $M=4/5$。由 $q\ge (1/4)g$，统一覆盖比例至少为 $(1/4)(1/5)/(4/5)=1/16$。因此从任一目标支持内的初值出发，经过 $n$ 轮的总变差距离最多是 $(15/16)^n$。这是一个由保守界给出的上限，并不表示所有建议 $h$ 的实际速度都相同。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 直接条件平均为 $(0+1+1+2)/4=1$。若四次补抽在给定路径后独立，补抽平均仍有条件均值 $1$，但方差为 $4\cdot2/4^2=1/2$。用条件均值代替补抽在给定这条路径时不再有随机性，却不把不同 $T$ 路径变成同一条；它没有消去路径间平均值的变化，也不会改变链的依赖结构。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 第六章的协方差和各方差因子在 $t=0$ 处仍严格正定或正值，因为所有 $v_j>0$ 且 $V_0>0$，故 $L(t;z)$ 连续延伸到 $L(0;z)>0$。在某个 $(0,\eta)$ 上，$L(t;z)\ge L(0;z)/2$，从而 $\int_0^\eta L(t;z)\,dt/t=\infty$。因此不能得到后验概率。虽然两个固定正点上的相对权重都有限，仍能写出形式上的接受比，但没有正规目标就不能用命题 10.1 宣称产物是后验样本。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 在先验和数据共同产生的实验中，$U$ 均匀且 $p(Y)=\mathbb E[U\mid Y]$。全方差公式给
$$
\frac1{12}=\operatorname{Var}(U)=\mathbb E[\operatorname{Var}(U\mid Y)]+\operatorname{Var}(p(Y)).
$$
所以方差不超过 $1/12$。等号当且仅当 $\operatorname{Var}(U\mid Y)=0$ 几乎必然，即 $U=p(Y)$ 几乎必然，在知道 $Y$ 后没有剩余的随机性。这是以联合模型计算的方差，不能视为固定每个参数后都已经证明的界。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $\tau=\sigma$ 给 $a=1/2$，故 $d=1/\sqrt3$。事件 $p(Y)\le0.05$ 等价于 $Z\ge\sqrt3\,\Phi^{-1}(0.95)$，概率为 $1-\Phi(\sqrt3\,\Phi^{-1}(0.95))$，显著小于 $0.05$。当 $\tau/\sigma\to0$，有 $a\to0,\ d\to1$，因此 $\Phi(-dZ)$ 收敛到均匀变量 $\Phi(-Z)$；当 $\tau/\sigma\to\infty$，$a\to1,\ d\to0$，故收敛到常数 $1/2$。这些都在先验生成的实验分布下解释。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 直接使用不小于，$Y=1$ 给 $1/2$，$Y=0$ 给 $1$，两值各占一半，当然不是均匀。随机打破并列时，$Y=1$ 得 $W/2$，$Y=0$ 得 $1/2+W/2$，分别均匀于下、上半区间。两个区间各占一半，于是总体恰是 $[0,1]$ 上的均匀分布。这里加入的 $W$ 独立于实验本身，不是将参数作额外拟合。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 当 $0<\alpha<1/2$ 时，事件是 $p(Y)\le\alpha$ 与 $p(Y)\ge1-\alpha$ 的并，用各自的 $2\alpha$ 上界得到至多 $\min(4\alpha,1)$；$\alpha=1/2$ 时上界 $1$ 仍适用。取 $\alpha=0.05/4=1/80$，可以保证给定联合模型下两端总概率不超过 $0.05$。这是安全上界，不说明实际超出概率恰为 $0.05$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 固定 $\theta$ 观察复演结果时，$D(Y^{\mathrm{rep}},\theta)$ 均匀于 $[0,1)$，所以 $U(y,\theta)=1-[(y+\theta)\bmod1]$。给定任意 $y$，后验 $\Theta$ 仍是均匀的，而把均匀角度平移后取模仍均匀。对 $U$ 积分即 $p(y)=1/2$。$U$ 具有均匀边缘分布；$p$ 则是对仍未确定的 $\Theta$ 作条件平均，二者可以有完全不同的分布。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 完整后验方差 $v=\tau^2/(1+\tau^2)<1$，合并两个指数得到
$$
\mathbb EW=\sqrt{2\pi}(1-v)^{-1/2}
=\sqrt{2\pi(1+\tau^2)}.
$$
其倒数就是先验预测 $N(0,1+\tau^2)$ 在零处的密度。当 $\tau^2=1$，$v=1/2$；二阶中要积分 $e^{\Theta^2}$，它恰好消去后验密度的二次衰减，因而二阶矩发散，而一阶期望仍有限。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 删除唯一观测，预测 $Y=1$ 的概率即先验的 $1/2$。保留观测时，完整后验把全部权重放在 $\Theta=1$，该处 $\ell_i=1$，所以完整后验倒数却得到 $1$。留一后验只在一半质量上有正似然，即 $q_i=1/2$；定理给 $\mathbb EW=q_i/p_i=(1/2)/(1/2)=1$，恰解释为何重算不了真实的 $p_i$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 记 $A=a+s,\ B=b+n-s$。留出一项成功后，后验是 $\operatorname{Beta}(A-1,B)$；由于确有成功被留出，$A>1$，所以预测成功概率是 $(A-1)/(A+B-1)$。完整后验 $\operatorname{Beta}(A,B)$ 下，$W=1/\Theta$，借助 Beta 积分，
$$
\mathbb EW=\frac{\mathrm B(A-1,B)}{\mathrm B(A,B)}
=\frac{A+B-1}{A-1},
$$
取倒数得同一结果。若算二阶则积分在 $\theta=0$ 附近正比于 $\theta^{A-3}$；在 $1$ 附近仍可积。于是二阶期望有限当且仅当 $A>2$，等号时也是发散。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 独立抽样及有限方差给 $\sqrt M(\overline W-1/p_i)\Rightarrow N(0,v_W)$。函数 $z\mapsto1/z$ 在 $1/p_i$ 处的导数是 $-p_i^2$，$z\mapsto-\log z$ 在该点的导数是 $-p_i$。一阶 Taylor 展开（以大数律控制余项）给两个极限方差分别为 $p_i^4v_W$ 与 $p_i^2v_W$。若 $v_W=0$，两个极限都退化为零；若抽样来自相关链，前面第一步就不能直接用此独立公式。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** $\log$ 严格凹，所以对 $1/\ell_i$ 或 $\ell_i$ 的任一 Jensen 比较，等号当且仅当似然在完整后验下几乎处处为常数。举例令完整后验两点各占一半，似然取值为 $1/5,4/5$。与此相容的留一后验两点权重依次是 $4/5,1/5$，对观测加权后两项确实相等。三个对数分数前的量分别是调和平均 $8/25$、几何平均 $2/5$、算术平均 $1/2$，严格递增，取对数仍严格递增。

</div>

## 第十三章　样本很多时，先验怎样让位给似然的曲率

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 后验为 Beta$(a+K_n,b+n-K_n)$，记总形状 $N=n+a+b$。后验均值为 $(a+K_n)/N$，方差为 $(a+K_n)(b+n-K_n)/(N^2(N+1))$。均值与 $K_n/n$ 的差是 $(a-(a+b)\widehat p_n)/N=O(n^{-1})$，所以 $\sqrt n$ 乘该差趋零。后验方差乘 $n$ 后趋于 $p_0(1-p_0)$，与定理 13.1 的正态矩一致。两阶矩相符本身并不是总变差极限的证明，那个结论仍要用密度。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 后验密度是先验密度乘以非负似然再归一化，所以仍只支撑于 $(0,0.4)$。区间 $(0.5,0.7)$ 与先验支撑不交，质量恒为零。若 $\widehat p_n\to0.6$，足够大时 $\widehat p_n>0.5$，故后验下 $\sqrt n(p-\widehat p_n)<-0.1\sqrt n$ 几乎必然。该缩放变量的质量向负无穷逃逸，不能弱收敛到有限正态，也不能用增大样本量把先验恒等于零的区域重新纳入。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 令 $u=\sqrt n(p-1/2)$。似然相对内部最大值的比为 $(1-4u^2/n)^{n/2}$，而先验贡献 $u^2/n$。忽略不影响归一化的常数及 $1/n$，得到未归一化密度 $u^2(1-4u^2/n)^{n/2}$，在 $|u|<\sqrt n/2$ 之外为零。它逐点趋于 $u^2e^{-2u^2}$ 并被该函数支配，故归一化极限密度为 $(4\sqrt2/\sqrt\pi)\,u^2e^{-2u^2}$。该密度在原点为零，内部点定理的正态密度在原点却为正。先验恰在集中点消失，留下了 $u^2$ 这一因子。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 由定理 13.1，给定几乎所有数据序列，后验 $U_n=\sqrt n(p-\widehat p_n)$ 是紧的。对任意固定 $M$，在 $|U_n|\le M$ 内，$p$ 和 $\widehat p_n$ 最终都落在 $p_0$ 的一个紧内部邻域；用均值定理和 $g'$ 的内部连续性，$\sqrt n(g(p)-g(\widehat p_n))-g'(p_0)U_n$ 在该集合上一致趋零。集合外后验概率可以通过取大 $M$ 变小，从而误差依后验概率趋零。$g'(p_0)=1/[p_0(1-p_0)]$，所以极限为 $N(0,1/[p_0(1-p_0)])$。整个论证没有在接近端点的地方使用导数界。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 覆盖事件等价于 $p_0\le Q_n(\gamma)$，即
$$
\sqrt n(\widehat p_n-p_0)\ge-\sqrt n(Q_n(\gamma)-\widehat p_n).
$$
右端趋于 $-\sqrt{v_0}z_\gamma$，左端弱收敛到 $N(0,v_0)$。将门槛用左右两个任意接近的常数夹住，依极限正态的连续性，覆盖概率趋于 $\Pr(N(0,1)\ge-z_\gamma)=\Phi(z_\gamma)=\gamma$。这里两个概率，一个用于后验分位数，一个用于重复采样覆盖，不能颠倒。

</div>

## 第十四章　一次成功也没有时，后验为什么不呈钟形

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 后验为 Beta$(1,n+1)$，故在 $0\le u\le n$ 时 $\Pr(U_n>u\mid K_n=0)=(1-u/n)^{n+1}$，在 $u>n$ 时为零。固定 $u\ge0$，极限是 $e^{-u}$，即率为 $1$ 的指数律，也即 Gamma$(1,1)$。精确分位数满足 $(1-q)^{n+1}=0.05$，所以 $q=1-(0.05)^{1/(n+1)}$，首阶为 $-\log(0.05)/n$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 此先验在零处的幂次是 $a-1=-1/2$，取 $k=2$，故 $np$ 趋至 Gamma$(5/2,1)$。其均值与方差均为 $5/2$，矩收敛给两个所求尺度的极限。精确后验为 Beta$(5/2,n-3/2)$，总形状 $n+1$，均值为 $(5/2)/(n+1)$，方差为 $(5/2)(n-3/2)/[(n+1)^2(n+2)]$。分别乘 $n$ 和 $n^2$，均趋于 $5/2$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 形状 $1+k$、率 $1$ 的 Gamma 分布的 Laplace 读数为 $(1+t)^{-(1+k)}$，可将积分中的指数率从 $1$ 改为 $1+t$ 得到。于是重复数据下该读数的弱极限是随机变量 $(1+t)^{-(1+K)}$，其中 $K\sim\mathrm{Poisson}(\lambda)$。利用 Poisson 的概率生成函数，随机极限的期望为
$$
\frac1{1+t}\exp\!\left[\lambda\big((1+t)^{-1}-1\big)\right].
$$
已观测到具体 $k$ 时的 Gamma 读数是对该数据的条件量；上式才是对随机计数再次取期望。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 全失败时，连续均匀部分的积分 $\int_0^1(1-p)^n\,dp=1/(n+1)$，故点质量的后验概率为 $w/[w+(1-w)/(n+1)]$，趋于 $1$。一旦有成功，零点后验概率恰为零。当 $p_n=\lambda/n$，全失败概率 $(1-\lambda/n)^n\to e^{-\lambda}$。因此比如对任何固定门槛 $0<s<1$，后验零点质量超过 $s$ 的概率趋向 $e^{-\lambda}$；这才是“趋近于一的分支”在重复数据下出现的频率。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 令 $q=1-p$，用“失败”一词代替“成功”。真实值变成 $q_0=0$，在反射后的先验中，零附近幂次是 $b-1$。由定理 14.1，$n(1-p)=nq$ 的后验依总变差趋于 Gamma$(b,1)$。先验和后验都没有在 $1$ 放点质量，任意固定的小于 $1$ 的后验分位水平，都得到严格小于 $1$ 的分位数。因此两端各留正后验尾概率的区间不会覆盖精确右端点。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** 三组均值依次为 $1,3,5$，每组内部两个偏差都是 $\pm1$，故 $S_W=2+2+2=6$。总组均值为三，组间平方和 $S_B=(1-3)^2+(3-3)^2+(5-3)^2=8$。用组内自由度 $J(r-1)=3$ 得 $\widehat u_{\rm mom}=2$；用组间自由度 $J-1=2$ 得均值方差估计四，再扣掉 $\widehat u_{\rm mom}/r=1$，所以 $\widehat t_{\rm mom}=3$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 两组均值同为二，故 $S_B=0$。组内平方和分别为 $(-2)^2+2^2=8$ 与 $(-1)^2+1^2=2$，合为十；自由度二，故 $\widehat u_{\rm mom}=5$。组间矩估计为 $0/1-5/2=-5/2$。它表示按当前样本估出来的组均值散布甚至小于估计的组均值测量方差，不表示组间真方差可以为负。无偏矩估计是两笔随机量作差，并没有把结果限制在非负域内。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 例如 $(u,t)=(4,1),(2,3)$ 都使每组单条读数服从 $N(\mu,5)$，且不同组独立，故观测联合分布相同。若同一组多测一次，两条读数共享 $\Theta_j$，总体协方差为 $t$，分别是一与三；这项组内跨读数协方差不再只看总和。（每条读数自身的方差仍是五。）

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 边缘方差依次为 $1+4/1=5$ 与 $1+4/4=2$。独立正态似然对共同均值的极大值为精度加权平均
$$
\widehat\mu=\frac{0/5+7/2}{1/5+1/2}=5 .
$$
其方差为总精度的倒数 $1/(1/5+1/2)=10/7$；这也能从两个独立均值线性组合的方差直接算出。四条读数组获更大权重，但因为有共同的组间方差，不是无穷大的权重。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 对每个 $r$，$S_B/(J-1)$ 的分布是 $(t+u/r)\chi^2_{J-1}/(J-1)$。当 $r\to\infty$，极限是 $t\chi^2_{J-1}/(J-1)$，方差 $2t^2/(J-1)>0$。若估计一致，应当依概率、从而依分布趋于常数 $t$，与这个非退化极限矛盾。重复读数让每个组水平知道得更准，却没有增加独立组水平的个数。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** 第一组的读数残差是 $-1,1$，第二组的读数残差是 $2$，所以 $\sum_{ji}(y_{ji}-\theta_j)^2=6$，总读数为三。于是在逆 Gamma 的形状、率约定下，$U\mid-\sim\operatorname{IG}(a_u+3/2,b_u+3)$。两组水平与 $\mu=0$ 的平方偏差和为 $1^2+2^2=5$，所以 $T\mid-\sim\operatorname{IG}(a_t+1,b_t+5/2)$。两次更新所用的自由计数不同。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** 两组均值的方差为五与二；加上先验精度 $1/2$，总精度为 $1/2+1/5+1/2=6/5$，故条件后验方差 $V_p=5/6$。线性项为 $1/2+0/5+7/2=4$，再乘 $V_p$，给 $m_p=10/3$。这里是给定 $u,t$ 后的共同均值不确定性；若它们也需积分，$M$ 的边缘后验一般不是这一条固定正态。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** 所有 $v_j$ 都等于 $\Lambda$、所有组内离差项都消失，所以两点 $\Lambda=5$ 处的观测似然相等。对固定的 $\Lambda$，数据不改 $\rho$ 的条件分布；但若先验中不同比值的 $\Lambda$ 对应不同的条件分布，更新后 $\Lambda$ 的混合权重变了，$\rho$ 的边缘图也能跟着改变。这不表示数据能在同一条总方差线上分辨两个分配。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** 代入 $u=\rho\Lambda,t=(1-\rho)\Lambda$，并乘 Jacobian $\Lambda$，先验密度正比于
$$
\rho^{a-1}(1-\rho)^{c-1}\Lambda^{a+c-1}e^{-\beta\Lambda}.
$$
它分解为 $\rho$ 的 Beta 密度核与 $\Lambda$ 的 Gamma 密度核，两个变量先验独立。似然只乘在 $\Lambda$ 那一部分，积分掉更新后的 $\Lambda$ 后 $\rho$ 的边缘后验仍为 $\operatorname{Beta}(a,c)$。这比前题一般情形更强，原因是本题共享率产生了先验独立性。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** 单条新读数包括新组的水平波动和这一条读数的测量波动，方差 $t+u$ 在两个分配下都是五。四条平均保持同一个新组水平，方差是 $t+u/4$，分别为 $1+4/4=2$ 与 $4+1/4=17/4$。单条读数相同的预测方差并不能替代对同一组内的依赖作建模。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** 参数 $a=(5-2)\cdot2=6$，观测平方范数为 $9$，故因子 $1-6/9=1/3$，估计为 $(1,0,0,0,0)$。在真实均值为零时，James–Stein 风险 $2\sigma^2=4$，直接估计风险 $d\sigma^2=10$，差六。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 因 $\mathbb E_\theta\|X\|^{-2}$ 有限且严格为正，风险差的符号由 $a(a-2(d-2)\sigma^2)$ 决定。两根之间 $0<a<2(d-2)\sigma^2$ 时严格为负；端点风险相等；区间外严格为正。这个比较对所有固定的 $\theta$ 同时成立。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 高斯密度在原点附近有严格正的下界。记 $r=\|x\|$，则 $\|\delta_a(x)-\theta\|\ge |a|/r-\|x-\theta\|$；对充分小的 $r$，右边至少是 $|a|/(2r)$。所以风险从小圆盘得到下界，常数倍于 $\int_0^\epsilon r^{-2}r\,dr$，发散。在二维时，奇点留下的可积条件已失败，不能用三维以上的分部积分公式硬代维数。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 令 $X'=X-b$。估计写成 $b+(1-(d-2)\sigma^2/\|X-b\|^2)(X-b)$，在 $X=b$ 处定义为 $b$。真实均值若是 $b$，则 $X'$ 的真实均值为零，平方误差在共同平移下不变，因此风险 $2\sigma^2$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 取 $g(x)=x^2$，高斯分部积分给 $\mathbb E[(X-\theta)X^2]=\sigma^2\mathbb E(2X)=2\sigma^2\theta$。令 $\varepsilon=X-\theta$ 展开，$\mathbb E[\varepsilon(\theta+\varepsilon)^2]=\theta^2\mathbb E\varepsilon+2\theta\mathbb E\varepsilon^2+\mathbb E\varepsilon^3=2\theta\sigma^2$。这次被积函数是多项式，在原点光滑，在无穷远由高斯尾控制，不用切去小球。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** $a=(5-2)\cdot1=3$，原因子 $1-3/2=-1/2$，正部因子零。给定 $\theta=0$，损失分别为 $(-1/2)^2r^2=1/2$ 与零，所以正部在该半径少付 $1/2$ 的平方损失。本题固定半径的比较不需要知道方向。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 用矩法估方差得到 $\hat\tau^2=8/6-1=1/3$，因子为 $(1/3)/(1+1/3)=1/4$，也等于 $1-6/8$。用倒尺度的无偏估计 $(d-2)/\|x\|^2=4/8$，相应因子 $1-4/8=1/2$。两个因子都为正，此次没有触到正部的截断点。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 保留 $\bar X\mathbf1$，残差 $u=X-\bar X\mathbf1$ 的空间维数是五，所以原规则为 $\bar X\mathbf1+(1-3/\|u\|^2)u$，当 $u=0$ 直接取 $\bar X\mathbf1$。若真实坐标全相同，真实均值在一维常数子空间内，保留分量的风险为一，残差空间中心为零、风险为二，总风险为三。直接估六个坐标的总风险则为六。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 若 $\tau^2=\sigma^2$，后验均值为 $X/2$，后验协方差为 $(\sigma^{-2}+\tau^{-2})^{-1}I=(\sigma^2/2)I$，故先验平均风险为 $d\sigma^2/2$。固定 $\theta$ 时，这个规则的风险却是 $d\sigma^2/4+\|\theta\|^2/4$；足够大的 $\|\theta\|$ 会使它超过直接估计的 $d\sigma^2$。平均最优不是逐点支配。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 误差为 $c(X-\theta)-(1-c)(\theta-b)$，交叉项的均值为零，因此风险 $c^2d\sigma^2+(1-c)^2\|\theta-b\|^2$。它超过 $d\sigma^2$ 当且仅当 $(1-c)^2\|\theta-b\|^2>(1-c^2)d\sigma^2$，即 $\|\theta-b\|^2>d\sigma^2(1+c)/(1-c)$。固定因子不随远离中心的程度调整，故不能逐参数支配直接估计。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 先验两格形状是 $(\alpha H(A),\alpha[1-H(A)])=(1,2)$，所以 $G(A)\sim\operatorname{Beta}(1,2)$，均值 $1/3$、方差 $2/(3^2\cdot4)=1/18$。四条落在 $A$、一条落在补集，后验为 $\operatorname{Beta}(5,3)$，均值 $5/8$、方差 $15/(8^2\cdot9)=5/192$。即使知道每条记录的精确位置，只查询这个格子的质量也使用这个后验。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** $1-B_j\sim\operatorname{Beta}(\alpha,1)$，其二阶矩为 $\alpha/(\alpha+2)$。由 $R_m=\prod_j(1-B_j)$ 和独立性，$\mathbb ER_m^2=[\alpha/(\alpha+2)]^m$，故 $P(R_m>\varepsilon)\le \varepsilon^{-2}[\alpha/(\alpha+2)]^m$。固定 $m$ 时，平均余量 $[\alpha/(\alpha+1)]^m$ 随 $\alpha$ 增大，二阶矩也增大。事实上可将每个 $1-B_j$ 共同实现为 $U_j^{1/\alpha}$，$U_j$ 均匀于 $(0,1)$，可见较大 $\alpha$ 使对应的余量逐项变大。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 第一格的边际原为 $\operatorname{Beta}(2,3)$。给第一格加一，变成 $\operatorname{Beta}(3,3)$，密度比是 $(5/2)q$；给第二格加一，变成 $\operatorname{Beta}(2,4)$，密度比为 $(5/3)(1-q)$。两种更新分别按 $2/5,3/5$ 混合，总密度比等于 $q+(1-q)=1$，所以混合后又是原来的边际分布。两格质量和恒为一，核对第一格已经核对整向量。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 把空间拆成 $A\cap B$、$A\setminus B$、$B\setminus A$ 和其余四格。若各格基准质量为 $h_i$，归一 Dirichlet 密度的二阶矩为 $\mathbb E q_iq_j=(\alpha h_i h_j+\mathbf1_{\{i=j\}}h_i)/(\alpha+1)$；这是把 $q_iq_j$ 乘进密度、将相应形状各加一后的正规化常数比。逐格相加得 $\mathbb E[G(A)G(B)]=[\alpha H(A)H(B)+H(A\cap B)]/(\alpha+1)$。减去均值乘积，得 $[H(A\cap B)-H(A)H(B)]/(\alpha+1)$。两者互不相交且都非零时，协方差严格为负。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 先更新得三格形状 $(3,2,4)$，再合并得到两格形状 $(5,4)$。先合并则先验两格形状 $(3,3)$，合并格与第三格的观察数分别为 $2,1$，结果也是 $(5,4)$。因此对合并后的质量两种后验没有差别；它不表示精细记录对前两格内部如何分份额没有信息。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 预测分母为 $\alpha+n=7$。由于基准测度无原子，新增项不会落在已见的那两个固定位置上，位置一、二分别由三次和两次既有记录贡献概率 $3/7,2/7$。基准部分的全部 $2/7$ 都给第三个值；三类相加为一。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** $\alpha=1$ 时 $(\alpha)_4=4!=24$。任一个两双块具体分区的分子是 $(2-1)!^2=1$，概率 $1/24$。四个序号的成对划分有三种，故型别概率 $1/8$。对于 $(3,1)$，每个具体分区的分子 $(3-1)!(1-1)!=2$，可任选哪条序号是单例，有四种，总概率 $8/24=1/3$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 四条记录的开启新值概率分别 $1,1/2,1/3,1/4$，且指示相互独立。因此 $\mathbb EK_4=1+1/2+1/3+1/4=25/12$，$\operatorname{Var}K_4=0+1/4+2/9+3/16=95/144$。它是不同成功率的 Bernoulli 和，第一项甚至恒为一；独立并不等于同分布。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 旧记录都为 $x$，复制部分不可能给 $y$。从基准抽取的概率为 $3/(3+n)$，此时 $y$ 的条件概率为 $3/4$，所以新观测值出现概率是 $9/[4(3+n)]$。剩余四分之一的基准抽取仍落在旧值 $x$，解释了「基准抽取」概率比「出现新值」概率大。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 全部不同对应 $n$ 个单例，(20.2) 给 $\alpha^n/(\alpha)_n$；全部相同对应一个大小 $n$ 的块，给 $\alpha(n-1)!/(\alpha)_n$。前者除以后者是 $\alpha^{n-1}/(n-1)!$。当 $n=1$，两个事件是同一个必然事件，两个概率与比值都为一，符合 $0!=1$ 的约定。

</div>


## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

后验精度为 $1/4+8=33/4$，方差 $v_n=4/33$；后验的线性系数是 $(1/4)\cdot1+8\cdot2=65/4$，所以均值为 $65/33=2-1/33$。后验标准差 $2/\sqrt{33}$ 略小于工作模型下仅用样本均值的标准差 $1/\sqrt8$，前者在精度上多计了先验的 $1/4$。精度增益与中心向先验均值收缩是同一次更新的两部分。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

真实均值为零、标准差为二。命题 21.1 给出后验集中位置零，定理 21.2 给出极限覆盖 $2\Phi(z_{0.975}/2)-1$，约 $0.673$，不是 $0.95$。真实质量全在 $\{-2,2\}$，而每个工作正态概率给这个集合零质量，所以真实概率不绝对连续于工作概率。相应 KL 散度对每一个工作参数都是无穷，不能靠它在这些参数中挑出唯一值。期望负工作对数密度仍是有限的严格凸二次函数，唯一最小值在零。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

代入先验精度 $n/c$，
$$
m_n=\frac{m_0/c+\bar X_n/s^2}{1/c+1/s^2}
=\frac{s^2m_0+c\bar X_n}{s^2+c}
\longrightarrow \frac{s^2m_0+c\theta_*}{s^2+c}
$$
几乎必然。先验权重 $s^2/(s^2+c)$ 没有消失；若 $m_0\ne\theta_*$，极限中心与目标有严格正的距离。同时方差 $v_n=1/[n(1/c+1/s^2)]$ 趋于零，所以区间最终几乎必然不包含 $\theta_*$，覆盖率趋于零。固定先验的条件不能随意省略。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

把每对合并可见 $\bar X_n=N^{-1}\sum_j Z_j$，所以 $\sqrt n(\bar X_n-\theta_*)$ 的极限方差是 $2\tau^2$，而不是 $\tau^2$。工作后验中心与 $\bar X_n$ 的差仍是 $O(n^{-1})$，原区间半宽乘 $\sqrt n$ 趋于 $z_{1-\alpha/2}\tau$。样本方差也只是把 $N$ 个平方误差各数两次，仍趋于 $\tau^2$，故重标后的半宽有同一极限。两种区间的极限覆盖都是 $2\Phi(z_{1-\alpha/2}/\sqrt2)-1<1-\alpha$。要修复误差条，应使用独立的 $N$ 对（或等效地估出中心的长期抽样方差），而不是提高边际方差的估计精度。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

设 $w=(n/s^2)/(v_0^{-1}+n/s^2)$，则 $m_n=(1-w)m_0+w\bar X_n$。因为 $\bar X_n\sim N(\theta_*,\tau^2/n)$，故 $m_n-\theta_*$ 的重复抽样分布为 $N(\delta,d^2)$，其中 $\delta=(1-w)(m_0-\theta_*)$ 是偏差，$d^2=w^2\tau^2/n$ 是抽样方差。设 $b=z_{1-\alpha/2}\sqrt{v_n}$，所求覆盖为
$$
\mathbb P(-b\le m_n-\theta_*\le b)
=\Phi((b-\delta)/d)-\Phi((-b-\delta)/d).
$$
这里方差 $d^2$ 与后验方差 $v_n$ 含义不同；有限样本下甚至在 $s=\tau$ 时，固定的先验收缩也可造成非零偏差。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

解 $H\widehat\theta=(3,0)^\top$ 得 $\widehat\theta=(2,-1)^\top$。后验精度为
$$
J+4H=\begin{pmatrix}9&4\\4&9\end{pmatrix},\qquad
V_n=\frac1{65}\begin{pmatrix}9&-4\\-4&9\end{pmatrix}.
$$
线性系数 $4\bar Z=(12,0)^\top$ 给 $m_n=(108/65,-48/65)^\top$。在此坐标下，两分量相对经验最小点分别变化 $-22/65$、$17/65$；由于曲率随方向不同，并非对两坐标都乘同一个收缩比例。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$B=\operatorname{diag}(1/4,4)$。当 $\eta=1$，工作区间宽度的极限相对于抽样标准差，在第一坐标为一，在第二坐标为 $1/2$。故极限覆盖分别为 $0.95$ 和 $2\Phi(z_{0.975}/2)-1\approx0.673$。改用 $\eta=1/4$，两条宽度都乘二，第二坐标恢复名义覆盖，第一坐标则变为 $2\Phi(2z_{0.975})-1>0.95$。升温能改善一个方向，不表示每个方向都改善。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

乘两边的 $H^{-1}=\operatorname{diag}(1/2,1)$ 得
$$
B=\begin{pmatrix}1&1/2\\1/2&2\end{pmatrix}.
$$
$a_+^\top Ba_+=4$，$a_-^\top Ba_-=2$，因为同一个交叉项在两个方向分别加一与减一。另一方面 $a_\pm^\top H^{-1}a_\pm/\eta=3/(2\eta)$，两工作宽度相同，不能同时等于两个不同的正确方差。即使只看这两个方向，也足以否定全局标量校准。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

把 $n$ 个中心化向量作为列排成矩阵 $Y$。它们的和为零，故 $Y$ 的列秩至多 $n-1$；而 $S_n=YY^\top/n$ 与 $Y$ 同秩，所以 $S_n$ 不能在 $n\le d$ 时正定。对固定 $d$，当 $n$ 增大最终会超过 $d$，且 $S_n\to S$ 与 $S$ 正定还保证其最小特征值最终严格为正。若改成 $d=n$，例如每个 $n$ 的样本都是 $d$ 维独立标准正态，真协方差是 $I_d$，但样本协方差秩始终不超过 $d-1$。固定维数结论不适用于这个序列。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

将 $\theta=T^{-1}\varphi$ 代入二次损失，得到 $H'=T^{-{\top}}HT^{-1}$、$Z_i'=T^{-{\top}}Z_i$，故 $S'=T^{-{\top}}ST^{-1}$。由 $(H')^{-1}=TH^{-1}T^\top$ 得 $B'=TBT^\top$，样本对应 $B_n'=TB_nT^\top$。后验中心按线性变化为 $Tm_n$。在 (22.4) 中用 $(TB_nT^\top)^{-1}=T^{-{\top}}B_n^{-1}T^{-1}$，即可验证在新旧坐标的两个二次型数值相同。因此椭圆按 $T$ 搬动，校准后的分布也同时变换；各个平方根矩阵不必逐项交换。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 三种形状在 (23.2) 的共同分母为 $2\cdot3\cdot4=24$。只有一块的分子是 $2\cdot(1/2)(3/2)$，概率 $1/16$；有三块时分子是 $2\cdot(5/2)\cdot3$，概率 $5/8$。指定的两块分区分子为 $2\cdot(5/2)\cdot(1/2)$，概率 $5/48$。三种办法可挑出那对同块的指标，所以恰有两块的概率是 $3\cdot5/48=5/16$。三个形状的概率相加为一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 首条必开新块，所以 $K_2=1$ 加上参数 $(\theta+\alpha)/(\theta+1)$ 的指示，期望 $1+(\theta+\alpha)/(\theta+1)$。当 $\alpha>0$，把 $n=2$ 代入 (23.3)，展开 $(1+\alpha/\theta)(1+\alpha/(\theta+1))-1$ 后得到同一个数；$\alpha=0$ 可直接从预测计算。同样的 $\theta$ 下，增加 $\alpha$ 会在这一步增加开第二块的概率。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 取 $j=1$，平均单例数是 $n\theta(\theta+\alpha)^{\overline{n-1}}/(\theta)^{\overline n}$。单例可能同时出现许多个，因此这是计数期望，不是计数至少为一的概率。取 $j=n$，最多一个块能占满样本，因此 $K_{n,n}$ 是“整个样本只有一块”的指标，其期望就是概率 $\theta(1-\alpha)^{\overline{n-1}}/(\theta)^{\overline n}$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 固定分区与样本量时，$\prod_{r=0}^{k-1}(\theta+r\alpha)\to\theta^k$，而 $(1-\alpha)^{\overline{n_j-1}}\to(n_j-1)!$。于是指定分区的概率趋于 $\theta^k\prod_j(n_j-1)!/(\theta)^{\overline n}$。另一方面，旧块预测概率趋于 $n_j/(\theta+n)$，开块概率趋于 $\theta/(\theta+n)$。按这个无折扣规则逐步相乘，旧块成长给各阶乘、开块给 $\theta^k$，与概率公式一致。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 对 $n\ge1$，可见类别始终只有一个，而 $K_n$ 仍依 (23.1) 从一出发、可以继续增加。若两条记录属于同一潜在块，它们一定有同一个块标签；相同标签却可能来自两个独立新块恰好获得同一个标签。在无原子基准下，后者概率为零；标签完全一样的极端情形说明不满足这个条件就不能用可见类别数直接读出潜在块数。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** $q_1=(2+1/2)/3=5/6$，$c_2=(5/2)(7/2)/(2\cdot3)=35/24$，故 $\mathbb E(M_2-M_1)^2=q_1(1-q_1)c_2^{-2}=(5/36)(24/35)^2=16/245$。鞅差之间二阶正交，$M_n$ 又在 $L^2$ 中收敛，所以极限的方差至少包括这个严格为正的数。乘上固定非零因子得到的 $S$ 也不可能恒定。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** 比值可写成 $\Gamma(\theta+n-\alpha)\Gamma(\theta+1)/[\Gamma(\theta+1-\alpha)\Gamma(\theta+n)]$，所以乘 $n^\alpha$ 后趋于 $\Gamma(\theta+1)/\Gamma(\theta+1-\alpha)$；再乘 $\alpha/\theta$，极限是 $\alpha\Gamma(\theta)/\Gamma(\theta+1-\alpha)$。几乎必然收敛先结合 Fatou 给出正性和期望上界，不能自动交换期望与极限。命题用某个 $r>1$ 的有界矩给统一可积，才获得等号。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 此时 $\theta/\alpha=2$，所以三个正矩依次为 $2/\Gamma(3/2)=4/\sqrt\pi$、$6/\Gamma(2)=6$、$24/\Gamma(5/2)=32/\sqrt\pi$。逆矩是 $(1/2)/\Gamma(3/2)=1/\sqrt\pi$。这些是极限 $K_n/n^\alpha$ 的矩；实际第一条记录必开块，$K_1=1$ 没有任何抽样波动，不能和随机倍数 $S$ 混为一谈。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 将比值重写为 $(K_n/n^\alpha)/(\mathbb E K_n/n^\alpha)$。分母趋于正数 $\theta\Gamma(\theta)/[\alpha\Gamma(\theta+\alpha)]=\mathbb ES$，分子几乎必然趋于 $S$，故比值的极限是 $S/\mathbb ES$。早期开出不同的块数会改变后续的开块概率，归一化鞅记录了这部分随机性；其极限方差严格为正，不能用确定的平均数取代。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 对 $\varepsilon>0$，$\Pr(S\le\varepsilon)=\Pr(S^{-1}\ge1/\varepsilon)\le\varepsilon\mathbb E S^{-1}=\varepsilon\alpha\Gamma(\theta)/\Gamma(\theta+1-\alpha)$。这是小值事件的概率上界，不是说它在某个正阈值下为零。若要得到确定的正下界，需要额外证明 $S^{-1}$ 几乎处处有一个有限的统一上界。仅有有限一阶矩做不到；例如均匀分布在 $(0,1)$ 的 $U$ 满足 $\mathbb E(1/\sqrt U)=2$，但 $\sqrt U$ 可以任意接近零。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

两点中心为 $(2,1)^\top$，偏差是 $(-1,-1)^\top,(1,1)^\top$，所以 $S=\left(\begin{smallmatrix}2&2\\2&2\end{smallmatrix}\right)$。$\kappa_n=4,\ m_n=(1,1/2)^\top,\ \nu_n=6$，新旧中心的外积系数 $2\cdot2/4=1$，故
$$
\Psi_n=I+S+\begin{pmatrix}4&2\\2&1\end{pmatrix}
=\begin{pmatrix}7&4\\4&4\end{pmatrix},\qquad
|\Psi_n|=28-16=12.
$$
样本散布只有秩一，但后验尺度是正定的。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$S=0,\bar x=z$。因此 $\Psi_n-\Psi_0=\frac{\kappa_0n}{\kappa_0+n}(z-m_0)(z-m_0)^\top$。若 $z=m_0$，它是零矩阵；若两中心不同，则任意方向 $u$ 的增量二次型正比于 $[u^\top(z-m_0)]^2$，恰在与差向量垂直的方向为零。两种情况自由度仍都增加 $n$，不能把尺度不动理解为后验不动。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$m'_n=Am_n+d=(3,1/2)^\top$。尺度为 $A\Psi_nA^\top=\left(\begin{smallmatrix}28&24\\24&36\end{smallmatrix}\right)$，因为合同保留交叉项但乘上两个方向的比例。样本点是两个，且 $|\det A|=6$，所以新坐标的密度为原密度乘 $6^{-2}=1/36$。同一因子也可由 (25.3) 的两个行列式幂次相减得到。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$\kappa_n=2,\nu_n=4,\Psi_n=\Psi_0=I$。$\Gamma_2(2)/\Gamma_2(3/2)=\Gamma(2)\Gamma(3/2)/[\Gamma(3/2)\Gamma(1)]=1$。于是 (25.3) 给 $\pi^{-1}(1/2)^1=1/(2\pi)$，这是密度值，不是观测恰好等于零的概率。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

写原始一阶和 $b=\kappa_0m_0+\sum_i x_i$，则 $m_n=b/\kappa_n$。将中心散布和中心差外积展开可得
$$
\Psi_n=\Psi_0+\sum_i x_i x_i^\top+\kappa_0m_0m_0^\top-\kappa_n m_nm_n^\top.
$$
每一批增加的原始矩阵和、向量和与样本量都是可加的；逐批展开时，前一次的负中心项恰被下次的正中心项抵消。最终 $\kappa_n,\nu_n$ 都只增总样本数，$m_n,\Psi_n$ 也只用上式的总和，所以后验相同。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

二者自由度同为 $6-2+1=5$。均值后验的尺度为 $\Psi_n/(4\cdot5)=\Psi_n/20$，预测尺度为 $(1+1/4)\Psi_n/5=\Psi_n/4$。从尺度换到协方差都应乘 $5/(5-2)=5/3$，得到 $\Psi_n/12$ 与 $5\Psi_n/12$。两者位置相同，但预测叠加了新观测固有波动。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$d=3$、位置为 $m$、一维尺度参数为 $\sqrt{c\Psi/d}=\sqrt2$。式 (26.2) 为
$$
p(z)=\frac{2}{\pi\sqrt6}\left(1+\frac{(z-m)^2}{6}\right)^{-2}.
$$
方差为 $c\Psi/(d-2)=6$，不是尺度平方 $2$。给定混合量 $W$ 时方差为 $6/W$，积分要用 $\mathbb E W^{-1}=1$；把随机 $W$ 偷换成其均值 $3$ 才会错得 $2$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

第一组三点的均值是 $(1/3,1/3)$，中心散布为 $\left(\begin{smallmatrix}2/3&-1/3\\-1/3&2/3\end{smallmatrix}\right)$，行列式 $1/3>0$，后验可归一。预测自由度 $n-p=1$，虽然有位置参数，却无一阶绝对矩。第二组 $\bar x=(1,0)$、$S=\operatorname{diag}(2,0)$，只有秩一，故 (26.4) 无法归一为后验。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

正定散布保证两种样本量下后验都存在。$n=4$ 的预测自由度为 $2$，一阶矩存在但二阶矩发散；$n=5$ 时自由度为 $3$，均值和协方差都存在。一般需要 $S\succ0$ 及 $n-p>2$，所以至少 $p+3$ 个样本；只有数量而没有满仿射秩仍不够。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

投影到非零向量 $u$，预测相关系数为 $1/(4+1)=1/5$。独立抽样令这项相关消失，忽略两个预测共用的均值不确定性；它也不能保持共用随机协方差引起的联合尾部结构。另一方面，令两次未来观测相减，共同均值在给定 $(\mu,\Sigma)$ 时消去；各自独立新误差的方差相加。差的分布不再依赖 $\mu$，所以仅条件于 $\Sigma$ 时，方向方差仍为 $2u^\top\Sigma u$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

矩母函数是 $0.1e^{2t^2-100t}+0.9e^{t^2/2+90t}$。除以第一项的指数 $e^{2t^2-100t}$ 后，第二项变成 $0.9e^{-3t^2/2+190t}\to0$，故极限为 $0.1$。尽管第二项均值更高、权重也更大，先比较的仍是控制二次增长的方差。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

第一份混合的均值为零，方差是组内方差一加组间均值方差一，等于二；第二份的均值和方差也是零、二。第一份的矩母函数为 $e^{t^2/2}\cosh t$，第二份为 $e^{t^2}$；其比随 $t\to+\infty$ 趋于零，故不相等。也可算第一份的四阶矩为 $1+6+3=10$，第二份的正态四阶矩为 $3\cdot2^2=12$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

在 $-1$ 处至少有第一个成分给出的 $r/(2\sqrt{2\pi})$；在 $0,1$ 处，至少各有第二个成分给出的 $1/(2\sqrt{2\pi})$ 与 $e^{-1/2}/(2\sqrt{2\pi})$。所以似然至少为 $r e^{-1/2}/[8(2\pi)^{3/2}]$，随 $r$ 线性发散。若所有标准差至少为 $h$，每个成分的密度在任一点都不超过 $1/(h\sqrt{2\pi})$，加权平均仍不超过它，故三点的联合似然不超过 $[1/(h\sqrt{2\pi})]^3$。这个界本身不需要把均值也限制在紧区间；正文的紧区间另用于保证上确界能取到。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

标签交换把 $\mu_1<\mu_2$ 变成 $\mu_2<\mu_1$，其概率不变；并列为零，故两事件各占 $1/2$。对同样的原因，差值的后验律关于零对称，可积时其均值为零。这两个数字不能区分成分靠得很近、还是分得很开。相反，绝对差不因交换而变化，后验期望量的是两个均值的平均间距；假设不并列时它严格大于零，但间距一项仍不能单独告诉我们每个成分的权重和离散程度。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

边际积分是 $(2\pi)^{-1/2}\int_0^1 \sigma^{-1}e^{-x^2/(2\sigma^2)}\,d\sigma$。当 $x=0$，指数恒一，便是发散的 $\int_0^1d\sigma/\sigma$。若 $x\ne0$，令 $u=1/\sigma$，化为在 $u\ge1$ 上积分 $u^{-1}e^{-x^2u^2/2}$，由高斯尾控制而有限。由于每个 $\sigma$ 下关于 $x$ 的正态密度积分为一，Tonelli 给边际对 $x$ 的积分也为一。单点无穷值在 Lebesgue 意义下没有正质量，因而不矛盾；它提醒我们在给定的特殊数据处仍须核查贝叶斯归一常数。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

两个指标组成一块时，可选择 $K$ 个标签中的一个，故 (28.3) 去掉数据项的概率是
$$
\frac{K\alpha(\alpha+1)}{(K\alpha)(K\alpha+1)}
=\frac{\alpha+1}{K\alpha+1}.
$$
两个单点块则要用两个不同标签，概率是 $K(K-1)\alpha^2/[(K\alpha)(K\alpha+1)]=(K-1)\alpha/(K\alpha+1)$。两数之和是一；当 $K=1$，分组事件自然概率为零。这里“哪一块是第一个”只是为其挂标签时使用的临时顺序。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

上一题给先验同组与分组的概率为 $2/3,1/3$，先验赔率是二。由 (28.1)，两个零共用均值的边际密度为 $(2\pi)^{-1}/\sqrt3$，分别用两次新均值的密度乘积为 $(2\pi)^{-1}/2$。所以数据的密度比是 $2/\sqrt3$，后验同组赔率为 $4/\sqrt3$，概率
$$
\frac{4}{4+\sqrt3}.
$$
标签命名的个数已在 (28.3) 的分区先验内算过，不能在看到零读数之后再把同组的后验权重乘一次。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

现有组有 $n_S=2$、记录和为二，均值后验是 $N(2/3,1/3)$，故组内预测为 $N(2/3,4/3)$。新组预测为 $N(0,2)$。在 $x=1$ 时，两预测密度之比为
$$
\sqrt{\frac32}\,\exp\!\left(\frac14-\frac1{24}\right)
=\sqrt{\frac32}\,e^{5/24}.
$$
计数权重分别是 $n_S+\alpha=3$ 和 $(K-k)\alpha=2$，所以加入旧组对另开新组的条件赔率为 $(3/2)\sqrt{3/2}\,e^{5/24}$。这里把两个空标签合并为一个新组事件。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

令 $f_S(y)$ 为基于组 $S$ 的单点预测，$f_0(y)$ 为使用新均值的先验预测 $N(0,\sigma^2+\tau^2)$ 密度。给定当前分区，可写
$$
p(y\mid \mathcal P,x)=
\frac{\sum_{S\in\mathcal P}(n_S+\alpha) f_S(y)
      +(K-k)\alpha f_0(y)}{n+K\alpha}.
$$
这是因为标签给定后权重的 Dirichlet 后验浓度为 $n_j+\alpha$，组均值后验又与权重条件独立，每个空组的预测都相同。公式对标签改名不变，故也就是已知无标签分区时的预测。若分区未知，再按 (28.3) 归一所得的分区后验概率，把这些预测密度加权平均；不能先任选一份最常见分区就称为完整后验预测。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

其余分区的 $k,n_S$ 固定。旧组计数因子 $n_S+\gamma/K$ 趋于 $n_S$，新组因子 $(K-k)\gamma/K$ 趋于 $\gamma$，各密度比和 $K$ 无关。故极限权重分别为 $n_S m(S\cup\{i\})/m(S)$ 与 $\gamma\,m(\{i\})$，再对这些量归一。只看先验而没有数据密度因子时，第一条记录占一个组，第二条按 $1:\gamma$ 选择旧组与新组，所以同组概率趋于 $1/(1+\gamma)$。练习 28.1 的精确式 $(1+\gamma/K)/(1+\gamma)$ 也给同一极限。

</div>
