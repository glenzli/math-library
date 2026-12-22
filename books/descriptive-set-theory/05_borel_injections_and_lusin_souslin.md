# 第五章　Borel 单射与 Lusin–Souslin 定理

把一个序列的奇数编号坐标删掉，保留偶数编号坐标。这个操作连续，但即使输入只取自闭集，得到的输出集合也可能不是 Borel 集：把第三章的闭关系 $(x,y)\in C$ 交错写成一个序列，再删掉记录 $y$ 的坐标，结果就是一个闭投影。现在给原来的问题加一个限制：每个可能的输出至多对应一个输入。单射性会改变什么？

本章仍在 $X=\mathbb N^{\mathbb N}$ 上工作。先把可测映射写成一个关系，再用第四章的分离定理找回可能的输入。最后还需把输入送回原关系验一次；只写出候选序列，并没有证明输出确实在像里。

## 5.1 可测映射的图像

**定义 5.1（相对 Borel 集与 Borel 映射）。** 对 $D\subseteq X$，称 $D$ 的子集为相对 Borel 集，如果它属于由 $D$ 的相对开集生成的 $\sigma$-代数。如果映射 $f:D\to X$ 对每个开集的原像都是 $D$ 中的相对 Borel 集，就称 $f$ 为 Borel 映射。把「开集」改成「Borel 集」给出同一条件：原像可与取补（在定义域内）和可数并交换。

相对 Borel 集恰是集合 $D\cap E$（$E$ 为 $X$ 中的 Borel 集）。一方面，这些迹组成包含所有相对开集的 $\sigma$-代数。另一方面，「与 $D$ 的交是相对 Borel 集」的那些 $E$ 在 $X$ 中组成包含所有开集的 $\sigma$-代数。于是如果 $D$ 本身是 $X$ 中的 Borel 集，$D$ 的相对 Borel 子集也是 $X$ 中的 Borel 集。

**引理 5.2（图像和像）。** 若 $D\subseteq X$ 为 Borel 集、$f:D\to X$ 为 Borel 映射，则
$$
G_f=\{(x,y)\in X\times X:x\in D,\ y=f(x)\}
$$
是 $X\times X$ 中的 Borel 集。并且对任意解析集 $A\subseteq X$ 满足 $A\subseteq D$，$f(A)$ 是解析集。

**证明。** 对 $i,j\in\mathbb N$，令 $V_{i,j}=\{y\in X:y(i)=j\}$。它既开又闭：是否属于它仅由有限前缀决定。令 $U_{i,j}=f^{-1}(V_{i,j})$，由相对 Borel 性与 $D$ 的 Borel 性，$U_{i,j}$ 是 $X$ 中的 Borel 集。图像可写为
$$
G_f=\bigcap_{i\in\mathbb N}\bigcup_{j\in\mathbb N}(U_{i,j}\times V_{i,j}).
$$
属于右边的点在 $i=0$ 处已保证 $x\in D$，接着每个坐标 $i$ 都要求 $f(x)(i)=y(i)$；反过来图像中的点逐项满足。矩形是两个坐标投影下的 Borel 原像的交，因此上式证明 $G_f$ 为 Borel 集。若 $D=\varnothing$，各 $U_{i,j}$ 都空，公式也给出空图像。

由推论 3.3，$G_f$ 解析；$A\times X$ 是 $A$ 的连续原像，也解析。于是 $G_f\cap(A\times X)$ 解析，向第二坐标投影正是 $f(A)$。命题 3.2 对第一坐标投影的结论可先交换两个坐标再使用。$\square$

这个结论没有用到单射性，因此它只能像第三章一样保证解析性。要把像认成 Borel 集，需要利用「同一输出不会对应两个不同坐标值」。

## 5.2 逐坐标恢复唯一原像

**定理 5.3（Lusin–Souslin 定理，Baire 空间情形）。** 设 $D\subseteq X$ 为 Borel 集，$f:D\to X$ 为 Borel 单射。则 $f(D)$ 是 $X$ 中的 Borel 集，且逆映射 $f^{-1}:f(D)\to D$ 相对 Borel 可测。特别地，任意 $D$ 中相对 Borel 的 $E$ 的像 $f(E)$ 都是 $X$ 中的 Borel 集。

**证明。** 固定坐标 $i$ 和数值 $j$。由引理 5.2，两集合
$$
P_{i,j}=f(D\cap V_{i,j}),\qquad Q_{i,j}=f(D\setminus V_{i,j})
$$
都解析，因为括号内是 $X$ 中的 Borel 集。单射性保证它们不交：一个输出若同时属于两边，就有两个分别属于 $V_{i,j}$ 和其补集的输入。用定理 4.3 取 Borel 集 $H_{i,j}$，使 $P_{i,j}\subseteq H_{i,j}$ 且 $H_{i,j}\cap Q_{i,j}=\varnothing$。对像中的点 $y=f(x)$，于是有
$$
y\in H_{i,j}\quad\Longleftrightarrow\quad x(i)=j.
$$
由此知道，每个像内的 $y$ 在固定 $i$ 上恰好落入一个 $H_{i,j}$。像外没有这个保证。

在整个 $X$ 上定义 $g:X\to X$：令 $g(y)(i)$ 取满足 $y\in H_{i,j}$ 的最小 $j$，没有这样的 $j$ 时取 $0$。对任意 $j>0$，$g(y)(i)=j$ 的点集为
$$
H_{i,j}\setminus\bigcup_{k<j} H_{i,k}.
$$
而 $g(y)(i)=0$ 的点集为 $H_{i,0}\cup(X\setminus\bigcup_j H_{i,j})$。这些都是 Borel 集。一个柱集的原像只需取有限个坐标条件的交，任意开集是可数个柱集的并。因此 $g$ 是 Borel 映射。对于每个 $x\in D$，由分离集在像内的性质得到 $g(f(x))=x$。

现在用图像验算：
$$
f(D)=\{y\in X:(g(y),y)\in G_f\}.
$$
若 $y=f(x)$，上面已经证明 $g(y)=x$，所以在右边。若右边成立，图像定义直接给出 $g(y)\in D$ 与 $f(g(y))=y$，所以 $y\in f(D)$。映射 $y\mapsto(g(y),y)$ 是 Borel 的：乘积空间的可数柱集矩形基的原像都是形如 $g^{-1}([s])\cap[t]$ 的 Borel 集。由引理 5.2 及等式，$f(D)$ 是 Borel 集。把 $g$ 限制到 $f(D)$，并将值域视为 $D$，就是所需的 Borel 逆映射。最后，对 $D$ 中相对 Borel 的 $E$，有 $f(E)=f(D)\cap g^{-1}(E)$；由于 $E$ 是 $X$ 中的 Borel 集，这也是 $X$ 中的 Borel 集。$\square$

## 5.3 单值关系的投影与拓扑界限

**推论 5.4（每个点至多一个见证）。** 设 $R\subseteq X\times X$ 是 Borel 集，且每个截面 $R_x=\{y\in X:(x,y)\in R\}$ 至多有一个点。则 $D=\{x:R_x\ne\varnothing\}$ 为 Borel 集，并且由 $R_x$ 中唯一一点定义的映射 $h:D\to X$ 为 Borel 映射。

**证明。** 把 $X\times X$ 经交错同胚视为 $X$，则 $R$ 是 Borel 定义域。在 $R$ 上，第一坐标投影为连续单射：两个关系点若第一坐标相等，由截面的条件其第二坐标也相等。定理 5.3 说明其像 $D$ 是 Borel 集，逆映射 $D\to R$ 相对 Borel 可测。把该逆映射接上连续的第二坐标投影，即得 $h$。$\square$

**例题 5.5（闭像也未必有连续逆）。** 对 $x\in X$，令 $m=x(0)$，定义 $F:X\to X$，使
$$
F(x)(2i)=
\begin{cases}
1,&m=i+1,\\
0,&m\ne i+1,
\end{cases}
\qquad
F(x)(2i+1)=x(i+1),\qquad i\in\mathbb N.
$$
每个输出坐标只检查一个输入坐标，所以任意输出柱集的原像为开集，$F$ 连续。由偶数坐标可找回 $m$：若有一个 $1$，其位置 $2i$ 指出 $m=i+1$；若全为零，则 $m=0$。奇数坐标给出余下所有输入项，故 $F$ 是单射。其像正是偶数坐标只取 $0,1$ 且至多出现一个 $1$ 的那些序列；上述回读方法给出所有这种序列的原像。违反该条件可由一个大于 $1$ 的偶数位，或两个均为 $1$ 的偶数位证实，故像闭。

令 $x_m$ 的首项为 $m$、其余为零。对 $m\ge1$，$F(x_m)$ 只有坐标 $2(m-1)$ 为 $1$，所以 $F(x_m)\to F(x_0)$。但所有 $m\ge1$ 的 $x_m$ 都不在包含 $x_0$ 的开集 $[\langle 0\rangle]$ 中。因而 $F^{-1}$ 在 $F(x_0)$ 处不连续。定理保证的是 Borel 逆，而不是到像的同胚。

对于多值关系，不能用任意一个候选值来代替对整个截面的分析。本章处理的是「至多一个值」的情况；多值时还要区分原来只是定义了一个投影，还是另有足够的条件保证可以按 Borel 规则取值。一般 Polish 空间的 Lusin–Souslin 定理可见 [Anush Tserunyan, *Introduction to Descriptive Set Theory*，定理 14.3](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=53)。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $D=\{x\in X:x(i)=1\text{ 对无穷多个 }i\text{ 成立}\}$，令 $f(x)(i)=2x(i)$（$x\in D$）。给出 $f(D)$ 的显式 $G_\delta$ 表示，并写出 $f(D)\to D$ 的连续逆。在 $X$ 上把候选逆定义为逐项取 $\lfloor y(i)/2\rfloor$，说明为什么只检查候选序列属于 $D$ 还不够。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $R\subseteq X\times X$ 只知道是解析集，且对每个 $x\in X$，$R_x$ 恰有一个点。证明按该点定义的 $h:X\to X$ 仍是 Borel 映射。若把「恰有一个」改为「至多一个」，给出投影域不是 Borel 的反例。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 把全零序列 $\mathbf 0$ 和全一序列 $\mathbf 1$ 交换，在其他点上保持恒等，得到 $T:X\to X$。证明它是 Borel 双射、逆也是 Borel 的，并确定 $T$ 的全部不连续点。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 设 Borel 集 $D$ 是可数个 Borel 集 $D_n$ 的并。Borel 映射 $f:D\to X$ 在每个 $D_n$ 上都是单射，但整体不一定单射。证明 $f(D)$ 是 Borel 集；构造 Borel 映射 $s:f(D)\to D$ 满足 $f(s(y))=y$，方法是在包含 $y$ 的像 $f(D_n)$ 中选择最小的 $n$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 分别检验定理 5.3 的两条限制：(a) 去掉 $D$ 在 $X$ 中是 Borel 集的要求，只保留 $f$ 相对连续且单射；(b) 保留 $D$ 闭、$f$ 连续，但去掉单射性。用定理 3.7 构造使 $f(D)$ 不是 Borel 集的例子。

</div>
