# 第四十二章　函数靠近哪个绑定，求值就替换哪个变量

上一章用有限执行树说明一条命令如何从初始状态走到终止状态。现在换成一个更小的表达式语言，只放布尔常量、条件和函数。要描述函数收到实参后怎样运行，先要回答两个问题。函数体里的变量归哪一个绑定，又应在什么时候把尚待计算的实参代进去？

本章把运行写成一次只走一步的关系。这样可以区分已经算出一个值、遇到没有规则可用的项，以及可以一直走下去的求值。同一套规则将作为下一章验证静态类型的对象。

## 42.1 用索引记录绑定

类型是有限表达式，由布尔类型 $\mathsf B$ 和函数类型 $A\to B$ 构成。原始项的语法为

$$
t ::= \underline n\mid \mathsf{tt}\mid\mathsf{ff}
      \mid\mathsf{if}(t,u,v)\mid\lambda[A].t\mid(t\,u),
      \qquad n\in\mathbb N.
$$

$\lambda[A].t$ 给参数加上注解 $A$，在其函数体 $t$ 内引入一个绑定。变量 $\underline0$ 指向离它最近的绑定，$\underline1$ 指向再外面一层，依此类推。这是以零为起点的 de Bruijn 索引。用通常的变量名书写，$\lambda x[A].\lambda y[B].x$ 写成 $\lambda[A].\lambda[B].\underline1$，而 $\lambda x[A].\lambda y[B].y$ 写成 $\lambda[A].\lambda[B].\underline0$。两个不同的绑定即使类型相同，索引仍能区分它们。

定义「项在深度 $d$ 有作用域」如下。变量 $\underline n$ 要求 $n<d$，两个布尔常量在任意深度都可用，应用的两部分与条件的三部分均在同一深度上检查，而函数体在深度 $d+1$ 检查。深度零合法的项称为**闭项**。例如 $\lambda[A].\underline0$ 是闭项，$\lambda[A].\underline1$ 仍需要一个外部绑定。原始语法允许索引超出所在深度，作用域条件专门标明哪些项可以由给定数量的绑定解释。

## 42.2 代换进入函数体时怎样移位

为了在求值时替换绑定，先定义两种结构递归。给定索引映射 $\rho:\mathbb N\to\mathbb N$，令 $\operatorname{ren}_\rho(\underline n)=\underline{\rho(n)}$。重命名保留布尔常量和类型注解，逐个处理应用与条件的子项。穿过函数绑定时，用提升后的映射

$$
\rho^+(0)=0,\qquad \rho^+(n+1)=\rho(n)+1
$$

对函数体重命名。这样最内层新绑定仍用索引零，原有绑定各向外隔了一层。记 $\operatorname{wk}(t)=\operatorname{ren}_{n\mapsto n+1}(t)$。例如

$$
\operatorname{wk}\bigl(\lambda[A].(\underline1\,\underline0)\bigr)
=\lambda[A].(\underline2\,\underline0).
$$

原来属于函数自己的 $\underline0$ 保持原位，指向函数外部的索引才向外移。

现在给定同时代换 $\sigma:\mathbb N\to\{\text{原始项}\}$。在变量处定义 $\underline n[\sigma]=\sigma(n)$，两个常量原样保留，应用和条件逐个处理子项。函数上的规则是

$$
(\lambda[A].t)[\sigma]=\lambda[A].\bigl(t[\sigma^+]\bigr),\qquad
\sigma^+(0)=\underline0,\qquad
\sigma^+(n+1)=\operatorname{wk}(\sigma(n)).
$$

把同时代换带入一个新增绑定时，它自己的索引零保持不变，而从外面插入的式子先做移位。这样来项所指的外部绑定不会被函数的新参数夺走。每次递归都向一个真子项下降，所述操作定义良好。

若对函数体 $t$ 代入实参 $s$ 并移除原参数的绑定，使用 $\sigma_s(0)=s$、$\sigma_s(n+1)=\underline n$，记 $t[s/0]=t[\sigma_s]$。除被替换的索引零外，原来向外跳过参数绑定的索引都少跳一层。若仍有嵌套绑定，就按上一式提升代换。

例如 $t=\lambda[A].\underline1$，且来项 $s=\underline0$ 指向周围上下文中的一个外部绑定。计算 $t[s/0]$ 时，要在内层函数体上用 $\sigma_s^+$。原来的 $\underline1$ 变为 $\operatorname{wk}(\underline0)=\underline1$，故结果是 $\lambda[A].\underline1$。若在函数体里直接写成 $\underline0$，就会错误地把外部变量变成新函数自己的参数。这里两个相同的书写结果对应于代换前后正确保留的绑定关系。

## 42.3 按值、小步和确定性

本章的**值**为 $\mathsf{tt}$、$\mathsf{ff}$ 和任意函数 $\lambda[A].t$。符号 $t\longrightarrow t'$ 表示一次求值步骤。对应用，先求左侧；左侧成为值之后才求右侧。对条件，只先求判断项。规则如下，其中 $v$ 表示值，其余小写字母表示原始项。

$$
\begin{aligned}
 t\to t' &\implies (t\,u)\to(t'\,u),\\
 u\to u' &\implies (v\,u)\to(v\,u'),\\
 ((\lambda[A].t)\,v)&\to t[v/0],\\
 t\to t' &\implies \mathsf{if}(t,u,w)\to\mathsf{if}(t',u,w),\\
 \mathsf{if}(\mathsf{tt},u,w)&\to u,\\
 \mathsf{if}(\mathsf{ff},u,w)&\to w.
\end{aligned}
$$

符号 $\to$ 在这些规则中简记 $\longrightarrow$。这些规则生成的关系只包含可以有限次使用这些规则得到的步骤。函数值本身不会向函数体内走。条件选择也只会进入选中的分支。

**命题 42.1（一次求值至多有一个结果）。** 对任意原始项 $t$，若 $t\to u$ 且 $t\to v$，则 $u=v$。

**证明。** 按项的结构归纳。变量、布尔常量与函数均没有直接匹配的求值规则。若是条件项，只有判断项能先走，归纳假设使它的下一步唯一。否则，判断项若恰为一个布尔常量，只有相应的选支规则，且布尔常量本身无可走步骤。若是应用，左项能走时它不是值，故只有左项规则可用，由归纳得下一步唯一。左项已是值时，右项能走便只能用右项规则；右项若已是值则无步骤可走，只有当左项是函数时才能做参数代换。代换是确定的结构递归，故结果也唯一。其他情形均无步，证毕。

例如令 $N=\lambda[\mathsf B].\mathsf{if}(\underline0,\mathsf{ff},\mathsf{tt})$。应用 $N\,((\lambda[\mathsf B].\underline0)\,\mathsf{tt})$ 时，先把右侧应用求到 $\mathsf{tt}$，再在 $N$ 的函数体代入它，得到 $\mathsf{if}(\mathsf{tt},\mathsf{ff},\mathsf{tt})$，最后返回 $\mathsf{ff}$。

## 42.4 值、堵住与发散

若一个项无步可走且不是值，称它**堵住**。例如 $(\mathsf{tt}\,\mathsf{ff})$ 的两个子项都已经是值，但左侧不是函数，故无法应用。若有无限求值序列 $t_0\to t_1\to\cdots$，则说 $t_0$ 的求值发散。取 $D=\lambda[\mathsf B].(\underline0\,\underline0)$，它按原始语法是一个函数值，且 $(D\,D)\to(D\,D)$，反复使用该步得到发散。这并不需要循环命令。它来自实参被代入两个位置。

由于求值确定，一个开始于某项的求值过程若有限步到值，便已结束；若有限步到堵住项，也无法再走；若产生无限序列，则没有在某一步同时终止。下一章用静态类型筛掉那些在合法用法中会遇到的堵住情形，证明类型沿每一步得到保留。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1** 判断 $\lambda[A].\lambda[B].(\underline1\,\underline0)$ 与 $\lambda[A].\underline1$ 是否闭合，逐个说明索引指向哪个绑定。再对第二个项计算一次 $\operatorname{wk}$。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2** 取 $t=\lambda[\mathsf B].(\underline1\,\underline0)$、$s=\lambda[\mathsf B].\underline1$。逐步计算 $t[s/0]$，说明原来在 $s$ 中指向外部的索引最后跳过了几个内层绑定。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3** 令 $I=\lambda[\mathsf B].\underline0$。逐步求值 $I\,\mathsf{if}(\mathsf{ff},\mathsf{tt},\mathsf{ff})$，指出每步使用的规则。若改成 $\mathsf{if}(\mathsf{tt},\mathsf{ff},(D\,D))$，其中 $D$ 是本章的自应用示例，整个条件会怎样求值？

</div>

<div data-mb-exercise="ch42-ex04">

**42.4** 分别判定 $(\mathsf{tt}\,\mathsf{ff})$、$\lambda[\mathsf B].(D\,D)$、$(D\,D)$ 是值、堵住项或会发散的项。对第二个项说明求值是否会进入函数体。

</div>

<div data-mb-exercise="ch42-ex05">

**42.5** 若索引映射 $\rho$ 把每个小于 $d$ 的自然数送到小于 $e$ 的自然数，证明在深度 $d$ 有作用域的 $t$ 经 $\operatorname{ren}_\rho$ 后在深度 $e$ 有作用域。用它推导 $\operatorname{wk}$ 的作用域性质，并举例说明为什么进入函数体时要提升映射。

</div>
