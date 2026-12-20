# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 照常运行时，$Z=X(XK)=X^2K=XK=Y$，其中 $X^2=X$ 是因为 $X$ 取值为 $0,1$。所以 $Z=1$ 恰好发生在 $H=K=1$，概率为 $(1/2)(1/2)=1/4$。条件事件 $Y=1$ 有正概率，且此时必有 $Z=1$，故 $P_M(Z=1\mid Y=1)=1$。

按定义 1.4，只替换 $Y$ 的方程时，$X=H$ 不变，原第三条方程给出 $Z=X\cdot 1=H$，故 $P_M(Z=1\mid\operatorname{do}(Y=1))=1/2$。若同时固定 $X=0,Y=1$，第三条方程给出 $Z=0\cdot 1=0$，所求概率为 $0$。原来成立的 $Z=Y$ 用到了 $Y=XK$；换掉这条方程后，不能继续使用这个等式。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 如例题 1.6，$H$ 与 $E$ 独立，且 $E=1$ 的概率为 $1/4$。对每个 $y\in\{0,1\}$，在 $H=y$ 时，$E=0$ 给出 $X=y$，$E=1$ 给出 $X=1-y$。所以按定义 1.3，
$$
P_M(X=y,Y=y)=\frac38,\qquad
P_M(X=1-y,Y=y)=\frac18.
$$
这给出了四个格子，恰与例题 1.6 相同。按定义 1.4，把 $X$ 的方程换成 $X=x$ 不会修改 $Y=H$，故 $x=0,1$ 时都有 $P_M(Y=1\mid\operatorname{do}(X=x))=1/2$。

这个模型以 $Y$ 居前，$Y,X$ 分别使用噪声 $H,E$。例题 1.6 的 $M_1$ 以 $X$ 居前，$X,Y$ 分别使用噪声 $H,E$。两者都满足题设的独立性要求，却在 $x=1$ 时分别给出 $1/2$ 与 $3/4$。由定义 1.7，目标量在该类上不可识别。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 在任何产生这张表的模型中，每个有正概率的噪声状态都给出 $X=1$，否则 $P_M(X=0)$ 会收到一项正质量。由命题 1.5，在这些状态上施加 $\operatorname{do}(X=1)$ 不改变原解。零概率状态不贡献质量，所以 $Q_1(M)=P_M(Y=1)=q$。这说明 $Q_1$ 在给定表处可识别。

为比较 $Q_0$，取二值噪声 $T$，令 $\Pr(T=1)=q$，允许 $q=0$ 或 $q=1$。对 $b=0,1$ 分别建立模型
$$
X=1,\qquad Y=XT+(1-X)b.
$$
两个模型照常运行时都给出 $(X,Y)=(1,T)$，因而产生给定的表。这也验证了该表在模型类中可达到。替换为 $X=0$ 后，$Y=b$，所以两模型的 $Q_0$ 分别为 $0$ 和 $1$。由定义 1.7，$Q_0$ 在给定表处不可识别。

在整个模型类上，$Q_1$ 也不可识别。例题 1.6 的两个模型都允许采用 $X,Y$ 的递推次序，观测表相同，但 $Q_1$ 不同。给定表处可识别并不要求其他表处也可识别。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。**

1. 取例题 1.6 的 $M_1$ 作为第一个模型。它的第二条方程是 $Y=X\oplus E$，对每个固定的噪声状态，改变 $X$ 都会改变右端。另建模型 $M_3$，仍令 $X=H$。写 $h=H(u)$、$e=E(u)$，将第二条方程定为 $Y=g(X,U)$，其中
   $$
   g(z,u)=
   \begin{cases}
   e,& h=0,\\
   z\oplus e,& h=1.
   \end{cases}
   $$
   在 $h=1$ 的状态上，两个可能的 $z$ 给出不同值，而这些状态都有正概率。照常运行时 $X=H$：若 $H=0$，输出 $E$；若 $H=1$，输出 $1-E$。这与 $M_1$ 逐状态相同，所以由定义 1.3，观测表相同。按定义 1.4 令 $X=1$ 后，$M_3$ 在 $H=0$ 时仍输出 $E$，在 $H=1$ 时输出 $1-E$。由 $H$ 与 $E$ 独立，$Q_1(M_3)=(1/2)(1/4)+(1/2)(3/4)=1/2$，而 $Q_1(M_1)=3/4$。

2. 对每个有正概率的 $u$，若原解中 $X(u)=x$，命题 1.5 保证干预后 $Y$ 不变。若 $X(u)\ne x$，则 $x=1-X(u)$。原输出为 $g(X(u),u)$，替换后的输出为 $g(x,u)$。这两个值都是二值的，由加强后的要求得知后者必为 $1-Y(u)$。因此，干预后 $Y=1$ 的正概率状态分成两组：原来 $X=x,Y=1$ 的状态，以及原来 $X\ne x,Y=0$ 的状态。按定义 1.4 保留原有质量并相加，得到
   $$
   Q_x(M)=P_M(X=x,Y=1)+P_M(X\ne x,Y=0).
   $$
   右边只依赖观测表，故由定义 1.7 可识别。这个公式没有除以 $P_M(X=x)$，所以该质量为零也不影响结论。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $\alpha=P(X=x,Y=1)$、$\beta=P(X\ne x)$。由命题 1.5，原来给出 $X=x$ 的状态经过干预不会改变 $Y$，对 $Q_x(M)$ 的总贡献恰为 $\alpha$。其余状态的总质量为 $\beta$，对 $Q_x(M)$ 的贡献介于 $0$ 与 $\beta$ 之间。因此任何兼容的模型都满足
$$
\alpha\le Q_x(M)\le \alpha+\beta.
$$

下面实现整个区间。取外生输入 $(A,B,T)$，令 $(A,B)$ 按表 $P$ 分布，令 $T$ 与 $(A,B)$ 独立且 $\Pr(T=1)=r$，其中 $r\in[0,1]$。这个外生状态集至多有八个取值，联合质量可直接取边际质量的乘积。令 $X=A$，第二条方程为 $Y=g(X,A,B,T)$，其中
$$
g(z,a,b,t)=
\begin{cases}
b,&z=a,\\
t,&z\ne a.
\end{cases}
$$
照常运行时，输入 $z$ 就是 $A$，所以 $(X,Y)=(A,B)$，观测分布确为 $P$。按定义 1.4 固定 $X=x$ 后，$A=x$ 的状态输出 $B$，$A\ne x$ 的状态输出 $T$。利用独立性，
$$
Q_x(M)=\Pr(A=x,B=1)+\Pr(A\ne x,T=1)=\alpha+\beta r.
$$
若 $\beta>0$，对任意所求值 $s\in[\alpha,\alpha+\beta]$，取 $r=(s-\alpha)/\beta$ 即可。其中 $P(X=x)=0$ 时，$\alpha=0,\beta=1$，整个 $[0,1]$ 都可实现。若 $P(X=x)=1$，则 $\beta=0$，区间只含 $\alpha$，上述构造取任何 $r$ 都实现它。

对例题 1.6 的表取 $x=1$，有 $\alpha=3/8$、$\beta=1/2$，所以全部可能值构成区间 $[3/8,7/8]$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 只改变 $U_Z$ 的分布，并未改变给定病情后的给药概率，也未改变给定治疗和病情后的康复概率。例 2.1 的表仍可使用。治疗的边缘概率为
$$
P(X=1)=\tfrac34\cdot\tfrac14+\tfrac14\cdot\tfrac34=\tfrac38.
$$
故 $P(X=0)=5/8$。分别计算两组的重症比例：
$$
P(Z=1\mid X=1)=\frac{(1/4)(3/4)}{3/8}=\tfrac12,\qquad
P(Z=1\mid X=0)=\frac{(1/4)(1/4)}{5/8}=\tfrac1{10}.
$$
于是
$$
\begin{aligned}
P(Y=1\mid X=1)&=\tfrac12\cdot\tfrac9{10}+\tfrac12\cdot\tfrac3{10}=\tfrac35,\\
P(Y=1\mid X=0)&=\tfrac9{10}\cdot\tfrac8{10}+\tfrac1{10}\cdot\tfrac2{10}=\tfrac{37}{50}.
\end{aligned}
$$
三个外生量仍相互独立，两种治疗在每层的概率也仍为正。由命题 2.6 和式（2.1），按总体的轻症比例 $3/4$ 和重症比例 $1/4$ 加权，得到
$$
\begin{aligned}
P(Y=1\mid\operatorname{do}(X=1))&=\tfrac34\cdot\tfrac9{10}+\tfrac14\cdot\tfrac3{10}=\tfrac34,\\
P(Y=1\mid\operatorname{do}(X=0))&=\tfrac34\cdot\tfrac8{10}+\tfrac14\cdot\tfrac2{10}=\tfrac{13}{20}.
\end{aligned}
$$
治疗减不治疗的观察概率差是 $-7/50$，干预概率差是 $1/10$，方向仍然相反。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 对每个 $z\in S_Z$，正值性保证 $p_x(z)>0$。在该层内，权重只在 $X=x$ 时非零，因此
$$
\mathbb E[W_x\mid Z=z]=\frac{P(X=x\mid Z=z)}{p_x(z)}=1.
$$
按 $P(Z=z)$ 加权求和，得到 $\mathbb E[W_x]=1$。再乘上 $Y=y$ 的指示量，层内期望变成
$$
\mathbb E[W_x\mathbf 1\{Y=y\}\mid Z=z]
=\frac{P(X=x,Y=y\mid Z=z)}{p_x(z)}
=P(Y=y\mid X=x,Z=z).
$$
再对 $z\in S_Z$ 用总体层权重求和，所得正是式（2.1）的右侧。题设满足命题 2.4 的独立性与正值性，故该和等于所求干预概率。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** $U_X$ 与 $U_Y$ 的独立性就是 $A$ 与 $B$ 的独立性。对任意二元取值 $a,z$，
$$
P(U_X=a,U_Z=z)=P(A=a,B=a\oplus z)=\tfrac14.
$$
所以 $U_Z$ 是公平的，且与 $U_X$ 独立。同样，对任意 $b,z$，$P(U_Y=b,U_Z=z)=P(B=b,A=b\oplus z)=1/4$。这证明了两两独立。也因此 $P(X=x\mid Z=z)=1/2$，两种治疗在每层都满足正值性。

在观察模型中，$Y=B\oplus(A\oplus B)=A=X$，所以 $P(Y=1\mid X=x,Z=z)=x$。式（2.1）的右侧等于 $x$，即对 $x=0,1$ 分别给出 $0,1$。

按定义 2.2，干预只替换 $X$ 的方程，不改变 $Z$ 或 $Y$ 的方程。对任一 $x$，都有 $Y_x=B\oplus Z=A$，所以真正的干预概率一律是 $1/2$。在任意一层，$P(Y_x=1\mid Z=z)=1/2$，而 $P(Y_x=1\mid X=1,Z=z)=1$，故命题 2.4 的条件独立假设失败。三个外生量两两独立并不能代替命题 2.6 中的相互独立：给定 $Z=z$ 后，$U_Y=U_X\oplus z$，二者仍各自公平，却不再独立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 对 $x=1$，两层的治疗概率都为正。三个外生量相互独立，故由命题 2.6 和式（2.1），
$$
P(Y=1\mid\operatorname{do}(X=1))
=\tfrac12\cdot\tfrac14+\tfrac12\cdot\tfrac34=\tfrac12.
$$
对 $x=0$，命题 2.6 仍给出 $Y_0$ 与 $X$ 的层内独立性。在 $Z=0$ 层，$P(X=0\mid Z=0)=1/2>0$，所以由命题 2.4 证明中的层内等式，$P(Y_0=1\mid Z=0)=P(Y=1\mid X=0,Z=0)=1/2$。在 $Z=1$ 层，记 $P(Y_0=1\mid Z=1)=\theta$。按 $Z$ 使用全概率公式，
$$
P(Y=1\mid\operatorname{do}(X=0))=\tfrac14+\tfrac12\theta,\qquad 0\le\theta\le 1.
$$
所以概率只能落在 $[1/4,3/4]$。

为实现任意给定的 $\theta$，取相互独立的公平二元外生量 $U_Z,U_X$，设 $Z=U_Z$，$X=\max(Z,U_X)$。令 $U_Y=(V,T)$ 独立于 $(U_Z,U_X)$，其中 $V$ 在 $\{1,2,3,4\}$ 上均匀分布，$T$ 独立于 $V$ 且 $P(T=1)=\theta$。在 $(X,Z)=(0,0),(1,0),(1,1)$ 三种情形下，分别令 $Y$ 等于 $\mathbf 1\{V\le 2\}$、$\mathbf 1\{V\le 1\}$、$\mathbf 1\{V\le 3\}$；在 $(X,Z)=(0,1)$ 时令 $Y=T$。前三种情形给出题设的观察概率。第四种在观察中不会发生，但干预设定 $X=0$ 后，它在 $Z=1$ 层发生，并给出所需的 $\theta$。因而区间的两个端点和所有中间值都可实现。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 把 $M$ 的方程代入 $Y$ 的方程，$Y$ 就是 $X,Z,(U_M,U_Y)$ 的函数。合并后的外生量 $(U_M,U_Y)$ 与 $U_Z,U_X$ 相互独立，且两种治疗在每个病情层均有正概率。所以可以按命题 2.6 用 $Z$ 调整。

给定 $X=x,Z=z$，$M=1$ 的概率为 $(1+2x)/4$。给定 $X=x,Z=z,M=m$，$U_Y$ 仍均匀分布，故康复概率为 $(8-6z+m)/10$。先对 $M$ 求和，得到
$$
P(Y=1\mid X=x,Z=z)=\frac{8-6z+(1+2x)/4}{10}.
$$
再按两个病情层各占一半加权，得到
$$
P(Y=1\mid\operatorname{do}(X=x))=\frac{5+(1+2x)/4}{10}.
$$
所以治疗与不治疗的康复概率分别为 $23/40$ 和 $21/40$，差为 $1/20$。

若按 $(Z,M)$ 分层，由于每个 $(z,x)$ 都有正概率，且给定 $x$ 时 $M$ 的两个取值都有正概率，所有层内概率都有定义。但按观察联合分布加权会给出
$$
\sum_{z,m}\frac{8-6z+m}{10}P(Z=z,M=m)
=\frac{8-6P(Z=1)+P(M=1)}{10}.
$$
原来的治疗比例仍为 $1/2$，所以 $P(M=1)=\tfrac12\cdot\tfrac14+\tfrac12\cdot\tfrac34=\tfrac12$。上式无论 $x$ 取何值均为 $11/20$，给出的差为零。真正改变 $X$ 时，各病情层的 $M=1$ 概率会随 $x$ 改变；后一种算法却对两种治疗使用了同一套中介权重，把经由 $M$ 传递的作用从比较中去掉了。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 两个档位的权重都为正，表中每个档位内的三个中介值也都具有正概率，故可用命题 3.2。先按原人群档位权重 $(2/3,1/3)$ 做内层加权。记 $b_m=p(Y=1\mid\operatorname{do}(M=m))$，则

$$
\begin{aligned}
b_0&=\tfrac23\cdot\tfrac15+\tfrac13\cdot\tfrac12=\tfrac3{10},\\
b_1&=\tfrac23\cdot\tfrac25+\tfrac13\cdot\tfrac7{10}=\tfrac12,\\
b_2&=\tfrac23\cdot\tfrac35+\tfrac13\cdot\tfrac9{10}=\tfrac7{10}.
\end{aligned}
$$

外层分别用两个档位的中介分布：

$$
\begin{aligned}
p(Y=1\mid\operatorname{do}(X=0))
&=\tfrac12\cdot\tfrac3{10}+\tfrac13\cdot\tfrac12+\tfrac16\cdot\tfrac7{10}
=\tfrac{13}{30},\\
p(Y=1\mid\operatorname{do}(X=1))
&=\tfrac16\cdot\tfrac3{10}+\tfrac13\cdot\tfrac12+\tfrac12\cdot\tfrac7{10}
=\tfrac{17}{30}.
\end{aligned}
$$

在观测中，$p(X=0,M=2)=1/9$，$p(X=1,M=2)=1/6$。所以只看 $M=2$ 的工件时，档位权重变为 $(2/5,3/5)$。据此，

$$
p(Y=1\mid M=2)=\tfrac25\cdot\tfrac35+\tfrac35\cdot\tfrac9{10}
=\tfrac{39}{50}.
$$

与 $b_2=7/10$ 比较，两者用的是同样的两个层内概率，区别只在档位权重：观察用 $p(x'\mid M=2)$，干预用 $p(x')$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 第一条成立。$X$ 的出箭头仍只有 $X\to M$，所以到 $Y$ 的有向路径必经 $M$。第二条也成立。从 $X$ 的入箭头起步，必须先走 $X\leftarrow U\to Y$，才能继续到 $M$。不论下一步走向 $M$ 还是 $V$，两支箭头都在 $Y$ 相遇；未取条件时，路径在那里堵住。第三条不成立，因为 $M\leftarrow V\to Y$ 在给定 $X$ 后仍开放。

按式（3.1）的因子化推导，增广图的联合分布为

$$
p(u)p(v)K_X(x\mid u)K_M(m\mid x,v)K_Y(y\mid m,u,v).
$$

对 $y,u$ 求和，得到 $p(x,m,v)=p(x)p(v)K_M(m\mid x,v)$。在 $p(x)>0$ 时，除以 $p(x)$ 并对 $v$ 求和，得

$$
p(m\mid x)=\sum_v p(v)K_M(m\mid x,v).
$$

固定 $X=x$ 时，截断式删去 $K_X$。再对 $y,u,v$ 求和，也得到 $\sum_v p(v)K_M(m\mid x,v)$。所以 $p(m\mid\operatorname{do}(X=x))=p(m\mid x)$ 仍成立。新增的共同原因妨碍的是用 $X$ 调整 $M$ 对 $Y$ 的作用，不是识别 $X$ 对 $M$ 的作用。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由命题 3.2 的外层加权，

$$
p(Y=1\mid\operatorname{do}(X=x))=(1-a_x)b_0+a_xb_1
=b_0+a_x(b_1-b_0).
$$

用 $x=1$ 的值减去 $x=0$ 的值，得到概率差 $(a_1-a_0)(b_1-b_0)$。所以 $a_1=a_0$ 时，干预概率差为零。

两个观测合格率仍可不同。在例题 3.3 中只把达温机制改为 $K_M(1\mid 0)=K_M(1\mid 1)=1/2$，其余机制不变。给定档位后，原料比例仍和例题中相同，四个层内合格率仍是 $0.25,0.45,0.55,0.75$。用新的达温权重各 $1/2$ 加权，低档组的观测合格率为 $(0.25+0.45)/2=0.35$，高档组为 $(0.55+0.75)/2=0.65$。改变档位不再改变达温机会，但按观测档位分组，仍会分出原料比例不同的两组。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。**

1. 两个档位都有正概率，且 $p(M=0\mid X=x)=1$。按第 3.2 节式（3.2）后的支撑说明，只需计算 $m=0$ 的项；每个正权重档位都有这一层的数据。对每个 $x,y$，
   
   $$
   p(y\mid\operatorname{do}(X=x))
   =\sum_{x'}p(y\mid M=0,X=x')p(x')
   =p(y).
   $$
   
   最后一步用到观测中 $M=0$ 恒成立。名义上存在但从未取到的 $m=1$，不需要任何层内数据。

2. 令 $K_Y(1\mid m,u)$ 如下，$K_Y(0\mid m,u)$ 取补数。两个模型分别取 $t=1/4$ 和 $t=3/4$。
   
   | $m$ | $u=0$ | $u=1$ |
   |---|---:|---:|
   | $0$ | $1/2$ | $1/4$ |
   | $1$ | $t$ | $1/2$ |
   
   自然状态下 $U=X=M$，所以只访问表的对角格。两个模型都给出 $p(x,m,y)=1/4$（当 $x=m$），而在 $x\ne m$ 时给出零。固定 $X=1$ 后，$M=1$，但 $U$ 仍是公平的二值变量。由式（3.3）的截断计算，
   
   $$
   p(Y=1\mid\operatorname{do}(X=1))
   =\tfrac12 t+\tfrac12\cdot\tfrac12.
   $$
   
   两个模型分别给出 $3/8$ 和 $5/8$。这里外层只需要 $m=1$，内层的 $X=0$ 却有正权重 $1/2$。缺少的正是 $p(Y=1\mid M=1,X=0)$：这个格子在观测中从未出现，但统一设置高档时，原来会用低档的那一类原料也会达温。

</div>
