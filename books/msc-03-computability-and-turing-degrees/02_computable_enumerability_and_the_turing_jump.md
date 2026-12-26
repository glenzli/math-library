# 第二章　相对可枚举性与图灵跳跃

一个集合可能有办法不断报告哪些数已经确认属于它，却没有办法在剩余情形中都及时回答“不属于”。停机集合就是这种信息的典型例子。即使枚举程序可以先向固定预言机查询，这个差别仍然存在。本章找出相对于同一个预言机时最强的可枚举集合，并用它定义图灵度的跳跃。

## 2.1　从半判定程序得到枚举

沿用[第一章](01_oracle_computation_and_turing_reducibility.md)的程序列表。固定 $B\subseteq\mathbb N$。称 $A\subseteq\mathbb N$ **相对于 $B$ 可计算枚举**，也写作 **$B$-c.e.**，若有一个编号 $e$ 满足
$$
x\in A\quad\Longleftrightarrow\quad\Phi_e^B(x)\downarrow .
\tag{2.1}
$$
这样的程序称为半判定程序。若 $x\in A$，它可以用任意自然数作为停机信号。若 $x\notin A$，它不停止。$B=\varnothing$ 时称 $A$ **可计算枚举**，简称 **c.e.**。

这一定义等价于存在一个带 $B$ 查询接口的枚举程序，随计算进行输出一份恰好覆盖 $A$ 的清单。清单可以重复、有限，甚至为空。由半判定得到枚举时，第 $s$ 阶段对 $x\le s$ 逐个做 $\Phi_{e,s}^B(x)$ 的有限测试，输出已见停机的各个 $x$。任何停机运行迟早被覆盖，发出的值都属于 $A$。反过来，为半判定 $x$ 可以模拟枚举，看到 $x$ 就停。即使枚举结束且没有看到 $x$，半判定程序也继续循环。

若 $A\le_T B$，在决定 $x$ 的程序后仅于答案为 $1$ 时停止，可见 $A$ 是 $B$-c.e.。反转这个筛选条件也说明补集是 $B$-c.e.。反过来，若 $A$ 及其补集都相对于 $B$ 可枚举，就在输入 $x$ 上轮流推进两份半判定的计算，谁先停便给出相应的成员资格。两个程序中恰有一个停，所以这给出 $A\le_T B$。

## 2.2　把一个输入送到另一个问题

若有一个普通的全可计算函数 $f:\mathbb N\to\mathbb N$ 使
$$
x\in A\quad\Longleftrightarrow\quad f(x)\in D,
$$
则称 $A$ **多一归约**到 $D$，记作 $A\le_m D$。求 $f(x)$ 的程序不需要预言机。随后只要问一次 $D$ 的成员资格便决定 $A$，所以 $A\le_m D$ 蕴含 $A\le_T D$。若 $D$ 已是 $B$-c.e.，先算 $f(x)$ 再运行 $D$ 的相对半判定程序，也说明 $A$ 是 $B$-c.e.。

定义 $B$ 的**图灵跳跃**为相对对角停机集合
$$
B'=\{e:\Phi_e^B(e)\downarrow\}.
\tag{2.2}
$$
记 $K=\varnothing'$ 为普通对角停机集。它与只列普通程序得到的对角停机集合彼此多一归约。一个方向从 $e$ 编译普通程序，忽略自己的输入，模拟 $\Phi_e^\varnothing(e)$ 并始终回答查询为 $0$。另一个方向从普通程序的编号 $d$ 编译一台不调用预言机的机器，忽略自身输入而运行该普通程序在 $d$ 上的计算。本章直接在[第一章编号](01_oracle_computation_and_turing_reducibility.md)中使用 $K$。

**定理 2.1（相对停机集的完备性和严格性）。** 对任意 $B\subseteq\mathbb N$，$B'$ 是 $B$-c.e.，且每个 $B$-c.e. 集合都可多一归约到 $B'$。此外
$$
B\le_m B',\qquad B'\not\le_T B .
\tag{2.3}
$$

**证明。** 直接运行 $\Phi_e^B(e)$ 可半判定 $B'$。若 $A$ 由编号 $p$ 的程序按 (2.1) 半判定，对每个 $x$ 写一台忽略自身输入、以 $B$ 为预言机模拟 $\Phi_p^B(x)$ 的机器。让它在模拟停机时返回 $0$。由 §1.1 的参数编译，给定 $x$ 可以不问 $B$，直接算出这台机器的编号 $f(x)$。于是在自己的编号上运行也有
$$
f(x)\in B'\quad\Longleftrightarrow\quad \Phi_p^B(x)\downarrow
\quad\Longleftrightarrow\quad x\in A .
$$
因此 $f$ 是所求多一归约。由于 $B$ 自己是 $B$-c.e.，同一结论给出 $B\le_m B'$。这时机器也可直接只问一次 $x\in B$，在答复为 $1$ 时停止。

为证严格性，假设编号 $q$ 的 $B$-程序决定 $B'$。写一台新机器，在输入 $x$ 时先运行 $\Phi_q^B(x)$，若它说 $x$ 不在 $B'$ 就停机，若它说 $x$ 在 $B'$ 就循环。记新机器自己的编号为 $d$，则
$$
d\in B'\quad\Longleftrightarrow\quad
\Phi_d^B(d)\downarrow\quad\Longleftrightarrow\quad
\Phi_q^B(d)=0\quad\Longleftrightarrow\quad d\notin B',
$$
矛盾。$\square$

于是 $K$ 是一个不可计算的 c.e. 集合，每个 c.e. 集合都多一归约到 $K$。它的图灵度记为 $\mathbf 0'$，是可计算枚举度的最大元。

**例题 2.2（允许分别写程序号与输入号）。** 固定一个可计算配对 $\langle e,x\rangle$，如
$$
\langle e,x\rangle=(e+x)(e+x+1)/2+x .
$$
由给定值可搜到唯一的一对指标。设 $H_B=\{\langle e,x\rangle:\Phi_e^B(x)\downarrow\}$。映射 $e\mapsto\langle e,e\rangle$ 给 $B'\le_m H_B$。反过来，从 $\langle e,x\rangle$ 算出那台忽略自身输入而模拟 $\Phi_e^B(x)$ 的机器编号，就给 $H_B\le_m B'$。因此对角形式与双输入形式可以互换使用。

## 2.3　跳跃怎样比较

**定理 2.3（跳跃的单调性）。** 若 $B\le_T C$，则 $B'\le_m C'$。从而 $\deg_T(B')$ 只依赖 $\deg_T(B)$，并且 $\deg_T(B)<\deg_T(B')$。

**证明。** 固定一台用 $C$ 决定 $B$ 的程序，记其编号为 $q$。给定 $e$，编译一台忽略自身输入的新机器。它在 $C$ 下模拟 $\Phi_e^B(e)$，每次模拟到对 $B$ 的查询 $y$，就运行 $\Phi_q^C(y)$，以所得成员资格继续。子程序总停且答复正确，因此这台机器恰在被模拟的 $\Phi_e^B(e)$ 停机时停机。由 $e,q$ 计算新机器编号 $g(e)$ 只是有限指令的组装。于是 $e\in B'$ 当且仅当 $g(e)\in C'$，即 $B'\le_m C'$。

若 $B\equiv_T C$，两个方向分别给出跳跃间的多一归约，从而有相同图灵度。最后，严格不等式是 (2.3) 在度偏序中的表述。$\square$

在普通 c.e. 集合的度之间，现在已有两端 $\mathbf 0$ 和 $\mathbf 0'$。它们之间能否出现其它 c.e. 度，要构造既能枚举、又不会让对角停机集归约进去的新集合。见[第三章](03_finite_injury_and_posts_problem.md)。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（轮流推进两个半判定）。** 若 $E,F$ 都是 $B$-c.e.，给出 $E\cup F$、$E\cap F$ 的相对半判定程序。说明把两个待模拟程序轮流推进，与在第一个程序停机以后才启动第二个有何区别。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（把输出值也作为条件）。** 固定 $y\in\mathbb N$，令 $G_y^B=\{\langle e,x\rangle:\Phi_e^B(x)\downarrow=y\}$。构造 $G_y^B\le_m B'$ 和 $B'\le_m G_y^B$，并说明两个编号变换怎样有效地依赖 $y$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（换一个更强的枚举接口）。** 若 $A$ 为 $B$-c.e. 且 $B\le_T C$，证明 $A$ 是 $C$-c.e.，并给出一种从原本的半判定编号和归约编号编译 $A\le_m C'$ 的办法。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（单次归约和补集）。** 证明 $\mathbb N\setminus B'$ 不是 $B$-c.e.。再证明 $B'$ 和它的补集彼此图灵等价，却不存在其中任一方向的多一归约。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（把跳跃再做一次）。** 令 $K'=\{e:\Phi_e^K(e)\downarrow\}$。证明 $\mathbf 0<\deg_T(K)<\deg_T(K')$，并证明 $K'$ 不是普通的 c.e. 集合。

</div>
