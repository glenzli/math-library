# 第二十七章　两份随机流合在一起，哪些源点可以换边

如果已经知道两份随机流的总重数，只是不知道每个副本属于哪一份，那么边权的比较就变成一个给平行边着色的计数题。可以沿一些边互换颜色，在不改总图的同时改变两色的奇点；是否能这样换，完全由支撑图的各个连通分量决定。这个小小的双射能把两点相关的平方变成一个连接概率，还能解释四点截断中的负号从何而来：四个源点一旦全连通，就会被三种配对同时算到。

## 27.1　固定总重数后，对有标签边作二色计数

沿用[第二十六章](26_ising_even_subgraphs_and_integer_random_currents.md)的有限零场铁磁 Ising 图与 $w(n)$。给定总流 $m=n_1+n_2$，将每条边复制 $m_e$ 次，给同边副本贴上不同标签。设 $B$ 是顶点集，记 $\mathsf E_B(m)$ 为“由 $m_e>0$ 的边组成的支撑图，每个连通分量都含偶数个 $B$ 的顶点”。没有边的孤立点也算一个分量。若 $B=\{x,y\}$ 且 $x\ne y$，这个事件就是 $x$ 与 $y$ 相连。

**定理 27.1（双流切换）。** 对任意 $A,B\subseteq V$，及总重数的任意有界实函数 $\Phi$，
$$
\sum_{\partial n_1=A,\,\partial n_2=B}
    w(n_1)w(n_2)\Phi(n_1+n_2)
=\sum_{\partial m_1=A\triangle B,\,\partial m_2=\varnothing}
    w(m_1)w(m_2)\Phi(m_1+m_2)\,
       \mathbf1_{\mathsf E_B(m_1+m_2)}.
\tag{27.1}
$$

**证明。** 固定总重数 $m$，其奇点为 $A\triangle B$，否则两边对应项皆空。把属第一份的副本染红，其余染蓝。给定两份重数时，红色副本的选择数为 $\prod_e\binom{m_e}{(n_1)_e}$，而
$$
 w(n_1)w(n_2)=w(m)\prod_e\binom{m_e}{(n_1)_e}.
\tag{27.2}
$$
于是固定 $m$ 的权重和等于 $w(m)$ 倍满足奇点要求的带标签染色数，再乘公共因子 $\Phi(m)$。若 $\mathsf E_B(m)$ 不成立，蓝边不可能有源点集 $B$，所以左项为零。

若该事件成立，给每个分量中的 $B$ 点两两配对，并在带标签的总图上取连接每对的路径。路径边集取对称差，得一个标签边集 $Q$，它的奇点恰为 $B$。将任何染色的 $Q$ 副本红蓝互换，其效果是把两个颜色的奇点各对称差一次 $B$，从 $(A,B)$ 换为 $(A\triangle B,\varnothing)$。同一操作做两次回到原染色，是双射。副本标签不能略过：同样的重数拆分可能对应不同数量的染色。最后汇总所有 $m$。因 $|\Phi|$ 有界，绝对值总和被常数倍 $\big(\sum_nw(n)\big)^2$ 控制，汇总合法。

只从原图知道 $x,y$ 相连，不能把右边的 $\mathbf1_{\mathsf E_B}$ 删去：某一次取到的总重数，可以恰在一条桥上为零。这是总流支撑的连通条件，不是原图的固定连通条件。

## 27.2　关联不等式和二点平方为什么是连接概率

**推论 27.2（两个直接结论）。** 任取 $A,B$，
$$
 \langle\sigma_{A\triangle B}\rangle
      -\langle\sigma_A\rangle\langle\sigma_B\rangle\ge0 .
\tag{27.3}
$$
若 $n_1,n_2$ 是两份独立空源流，则
$$
 \langle\sigma_x\sigma_y\rangle^2
   =\mathbb P_{\varnothing,\varnothing}(x\leftrightarrow y
                                      \text{ 于 }n_1+n_2),\qquad x\ne y .
\tag{27.4}
$$

**证明。** 在 (27.1) 取 $\Phi=1$，右边的指示数至多为一，得 $\mathcal Z_A\mathcal Z_B\le\mathcal Z_{A\triangle B}\mathcal Z_\varnothing$，再除以 $\mathcal Z_\varnothing^2$。若令 $A=B=\{x,y\}$，切换右边的两份源都是空集；$x,y$ 支撑相连正是指示事件，除同一常数直接得 (27.4)。即使某处耦合为零，空源归一化仍为正，因为全零重数总有权重一。

例如在有限图里直接对 $K_{xy}$ 求导，$\partial_{K_{xy}}\langle\sigma_A\rangle$ 正是式 (27.3) 中 $B=\{x,y\}$ 的左端，所以加大一条铁磁耦合不会减小任何这种自旋乘积期望。这不等于某个具体染色一定沿这条边连上，只是对期望的单调性陈述。

## 27.3　四点的三个配对，为什么会多算两份

取互异 $a,b,c,d$，令 $U=\{a,b,c,d\}$，定义四点截断量
$$
\begin{aligned}
\mathcal U_4={}&\langle\sigma_U\rangle
 -\langle\sigma_a\sigma_b\rangle\langle\sigma_c\sigma_d\rangle\\
 &-\langle\sigma_a\sigma_c\rangle\langle\sigma_b\sigma_d\rangle
 -\langle\sigma_a\sigma_d\rangle\langle\sigma_b\sigma_c\rangle .
\end{aligned}
\tag{27.5}
$$
零外场下，单点等奇数阶矩为零；因而此处四阶截断恰是去掉三个二二配对。令 $\mathsf C_U(m)$ 表示四个顶点全在总流的同一连通分量。

**定理 27.3（四点截断是非正的）。** 有非归一化恒等式
$$
 \mathcal U_4
   =-\frac{2}{\mathcal Z_\varnothing^2}
         \sum_{\partial n_1=U,\,\partial n_2=\varnothing}
          w(n_1)w(n_2)\,\mathbf1_{\mathsf C_U(n_1+n_2)}\ \le0.
\tag{27.6}
$$
在 $\mathcal Z_U>0$ 时，它也等于 $-2\langle\sigma_U\rangle$ 乘源为 $U,\varnothing$ 的两份独立随机流把四点全连上的概率。

**证明。** (27.1) 将每个二二配对的非归一化乘积送到同一份源约束 $(U,\varnothing)$，只需乘上其中一对顶点相连的指示数。例如第一项要 $c,d$ 同分量。固定总图有 $\partial(n_1+n_2)=U$，每个支撑分量的奇点数偶，故这四点要么恰分为两个二点分量，要么全在同一分量。在第一种情形，三份配对指示恰有一个为真；在第二种情形，三个都为真。于是从无配对限制的 $\mathcal Z_U\mathcal Z_\varnothing$ 减去三个乘积，对每个总图只剩 $1-1=0$ 或 $1-3=-2$。归一化得 (27.6)。若 $\mathcal Z_U=0$，相关的概率表述没有定义，但求和式仍成立，且两边为零。

这个结论只是对所设有限图、铁磁耦合与零外场的四阶截断。带磁场需要给求和记入额外项；趋向无限体积或临界参数也必须另证极限存在及所需的收敛，不由这一有限双射直接提供。

## 习题

<div data-mb-exercise="ch27-ex01">

**习题 27.1。** 三点链 $a-b-c$，固定总重数两条边各为一。从源为 $(\{a,b\},\{b,c\})$ 的染色出发，写出切换到 $(\{a,c\},\varnothing)$ 的标签边集和切换后的染色。

</div>

<div data-mb-exercise="ch27-ex02">

**习题 27.2。** 固定总图只有各一份的 $ab,cd$。若第二色的指定源为 $\{a,c\}$，解释为何没有染色；若指定 $\{a,b\}$，给出一个染色并说明第一色的源。

</div>

<div data-mb-exercise="ch27-ex03">

**习题 27.3。** 只有一条正耦合边 $xy$ 时，直接从两份独立空源流计算 $x,y$ 在总流中连通的概率；比较两点相关的平方。

</div>

<div data-mb-exercise="ch27-ex04">

**习题 27.4。** 四点链 $a-b-c-d$，各边 $t_1,t_2,t_3>0$。先用树上相关直接算 $\mathcal U_4$，再用式 (27.6) 核对：在源为 $U,\varnothing$ 的两份流条件下，哪一条边决定四点全连？

</div>

<div data-mb-exercise="ch27-ex05">

**习题 27.5。** 在三点链 $a-b-c$ 上，以 $t_1=\tanh K_{ab}$、$t_2=\tanh K_{bc}$。分别用直接求导与式 (27.3) 左端算 $\partial_{K_{bc}}\langle\sigma_a\sigma_c\rangle$，注意两个用于协方差的顶点集有公共顶点。

</div>

[解答见本册习题解答](SOLUTIONS.md#第二十七章)。
