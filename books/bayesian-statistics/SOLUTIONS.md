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
