# 第三十四章　同一个循环，为什么部分正确看最大不动点，终止却看最小不动点

上一章的循环不变式从入口罩住一整批状态。若只关心返回时结果正确，可以把不返回的状态也留在这批状态里；若要求程序一定返回，这些状态反而必须排除。两种读法都能写成“退出分支合起来，再与从一次循环体回来后的条件合并”，长得几乎一样。不同在于怎样取不动点：允许无穷等待时可取最大的自洽集合，必须返回时只能从立即退出的情况往前添有限执行。本章给出两个公式及其证明，再把有限执行改写成易于检查的自然数下降证书。

## 34.1 两种最弱前置都由后置决定

沿用有限推导关系。对命令 $C$ 与后置集合 $Q\subseteq S$，定义
$$
\begin{aligned}
\operatorname{wlp}_C(Q)&=\{s:\forall t,\ (C,s)\Downarrow t\ \Longrightarrow\ t\in Q\},\\
\operatorname{wp}_C(Q)&=\{s:\exists t\in Q,\ (C,s)\Downarrow t\}.
\end{aligned}
$$
第二式用到了确定性：有一个合格终态便等于必结束且给合格终态。本章不把这一存在式当作非确定程序的通用定义。它们都是相应意义的最弱前置，因为任一合格前置集合恰好包含在相应集合内；集合越大，要求越弱。$\operatorname{wlp}$ 是允许不结束的前置，$\operatorname{wp}$ 是要求结束的前置。

空操作时两者都是 $Q$，赋值 $a$ 时两者都是 $a^{-1}(Q)$。顺序命令的两种计算都从后往前：
$$
\operatorname{wlp}_{C;D}(Q)=\operatorname{wlp}_C(\operatorname{wlp}_D(Q)),\qquad
\operatorname{wp}_{C;D}(Q)=\operatorname{wp}_C(\operatorname{wp}_D(Q)). \tag{34.1}
$$
对第一式，若 $C$ 不返回，两边都允许；若返回中间态 $u$，彼此都要求 $D$ 从 $u$ 的任何终态合格。对第二式，有限执行恰包含第一段到中间态的推导及第二段到 $Q$ 的推导，这正是两次存在性检查。条件分支则把真、假两侧的前置集合按初态的守卫值切开，取并。以上运算都对后置集合单调。

## 34.2 循环的两个不动点

令 $W=\mathsf{while}\ b\ \mathsf{do}\ C$，$B=\{b=1\}$，固定外部后置条件 $Q$。只让一次循环体之后待检查的集合 $Z\subseteq S$ 变化，定义
$$
\begin{aligned}
\Phi_{\mathrm{par}}(Z)&=(Q\setminus B)\cup(B\cap \operatorname{wlp}_C(Z)),\\
\Phi_{\mathrm{tot}}(Z)&=(Q\setminus B)\cup(B\cap \operatorname{wp}_C(Z)).
\end{aligned} \tag{34.2}
$$
固定的 $Q$ 控制真正退出；$Z$ 是若循环体已完成、准备在下一轮开始时检查的条件，不能把整个式子的 $Q$ 和 $Z$ 一概互换。

**定理 34.1。** $\operatorname{wlp}_W(Q)$ 是 $\Phi_{\mathrm{par}}$ 的最大不动点，$\operatorname{wp}_W(Q)$ 是 $\Phi_{\mathrm{tot}}$ 的最小不动点。

**证明。** 分析循环有限推导的最后一条规则。假守卫直接返回，而真守卫只在循环体之后仍有循环返回时，才有完整返回。对允许不结束的一侧，这恰给 $Z=\Phi_{\mathrm{par}}(Z)$，其中 $Z=\operatorname{wlp}_W(Q)$。若任意集合 $I$ 满足 $I\subseteq\Phi_{\mathrm{par}}(I)$，则 $I\setminus B\subseteq Q$ 且循环体从 $I\cap B$ 返回时仍在 $I$；定理 33.1 给 $I\subseteq\operatorname{wlp}_W(Q)$。因而这个不动点大于任何其它不动点（也大于任何这样的后固定点）。

对必须返回的一侧，从 $Z_0=\varnothing$ 出发，定义 $Z_{n+1}=\Phi_{\mathrm{tot}}(Z_n)$。归纳可见 $Z_n$ 恰表示存在返回 $Q$ 的有限推导，且其中沿这个外层循环执行循环体的次数**小于** $n$；嵌在循环体内部的步数不是这里的计数。$Z_0$ 为无解，$Z_1$ 只允许直接退出；当守卫真，要先执行一次循环体，再从其结果用少于 $n$ 次的剩余推导，合计少于 $n+1$。因此
$$
\operatorname{wp}_W(Q)=\bigcup_{n\ge0}Z_n .
$$
这集合本身为不动点，由执行分解直接得到。任一 $I$ 若 $\Phi_{\mathrm{tot}}(I)\subseteq I$，单调性及 $Z_0\subseteq I$ 给每个 $Z_n\subseteq I$，取并得最小性。

也可在部分正确的一侧从 $U_0=S$ 往下迭代 $U_{n+1}=\Phi_{\mathrm{par}}(U_n)$。$\operatorname{wlp}_C$ 保持任意交：所有返回值同时满足各集合，等价于都在交中。故固定两个守卫分支后，$\Phi_{\mathrm{par}}$ 保持非空族的交，$\bigcap_{n\ge0}U_n$ 是不动点；任一不动点都在每个 $U_n$ 内，给最大点。自上和自下不能交换，否则会把不结束的状态误当成可返回，或反过来把它们误排除。

## 34.3 下降证书：每次回到循环头还剩更小的量

**定理 34.2。** 若 $I\setminus B\subseteq Q$，且有函数 $r:I\to\mathbb N$，使对每个 $s\in I\cap B$，循环体确实返回到某个 $t\in I$ 并满足 $r(t)<r(s)$，则 $I\subseteq \operatorname{wp}_W(Q)$。

**证明。** 按 $r(s)$ 作良基归纳。假守卫可立即退出，且在 $Q$。真守卫时，由证书先取得实际的循环体推导和 $t$；在 $t$ 上递归调用的量更小，归纳已给一份从 $t$ 返回 $Q$ 的循环推导。将两份有限推导用原循环规则接起来，便得所需。如果只保证“循环体若返回，秩就下降”，可能根本没有第一份推导，归纳无法开始。

反过来，若允许断言用任意状态子集、秩用任意自然数值函数，令 $I=\operatorname{wp}_W(Q)$，可在每个 $s\in I$ 定义 $r(s)$ 为它返回前的外层循环体执行次数。确定性还使这个次数不依赖所选推导：比较两个推导时，同一守卫给同一末条规则，真守卫下循环体终态相同，再归纳比较余下两份循环推导。真守卫时从 $s$ 走完一次到 $t$，有 $t\in I$ 且 $r(t)=r(s)-1$。因此抽象意义下，可返回区域自带这样的下降证书；这并不说能用语言里有限的简单算式自动找出它。

在上章除法循环，令秩为旧不变式里的 $r$ 坐标。守卫允许一次执行，且 $M>0$ 保证新余数 $r-M<r$。于是任何合法输入都能结束，与上章的部分正确性合起来给完整的商余证明。作为一份容易检查的上界，从 $r=N$ 出发最多做 $N$ 次循环体；若利用每步精确减去 $M$，还能给出更细的计数。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1** 在 $S=\mathbb N$ 上取 $W=\mathsf{while}\ x>0\ \mathsf{do}\ x:=x\mathbin{\dot{-}}1$，$Q=\{0\}$。求由空集起算的 $Z_n$，以及两种最弱前置条件。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2** 对 $\mathsf{while}\ \mathrm{true}\ \mathsf{do}\ \mathsf{skip}$，写出 (34.2) 的两个算子。比较任意 $Q$ 的部分正确前置和完全正确前置，并用最大、最小不动点解释。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3** 若某循环的循环体是 $\mathsf{while}\ \mathrm{true}\ \mathsf{do}\ \mathsf{skip}$，在外层的真守卫状态上，为什么“循环体若返回则自然数秩下降”可能无条件成立？能否由此证明外层循环结束？

</div>

<div data-mb-exercise="ch34-ex04">

**34.4** 在 $S=\mathbb N$ 上令 $W=\mathsf{while}\ x\ne0\ \mathsf{do}\ x:=x+1$，后置仍为 $\{0\}$。直接从执行关系计算 $\operatorname{wp}$ 与 $\operatorname{wlp}$，再核对 (34.2) 的最小、最大点。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5** 上章除法循环若输入 $N=17,M=5$，秩 $r$ 给的直接上界是几步？实际执行几步？用更新的精确等式证明一般步数，不要只把“大于零所以会降”当作精确计数。

</div>
