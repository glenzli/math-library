# 第三十二章　Artin–Rees 引理与完备化的正合性

想把一个模截到第 $n$ 阶，直接除以 $I^n$ 就好。若它是另一个模的子模，事情便有两个版本：先在子模里除以 $I^n$，还是先到大模里截断，再读出子模哪些元素还看得见？有限阶的答案可能确实不同。Artin–Rees 引理不强行让两者相等，而是给出一个固定的阶数差，保证取遍所有阶后不会漏掉任何信息。这正是完备化仍能保住短正合列的原因。

## 32.1　两种过滤和固定的阶数差

设 $A$ 为交换 Noether 环、$I$ 为理想、$M$ 为有限生成的 $A$ 模，$N\subseteq M$。令 $I^0=A$。子模的自身过滤是 $I^nN$；由包含到 $M$ 得到的过滤记作 $J_n=N\cap I^nM$。总有 $I^nN\subseteq J_n$，但一般严格：在 $A=k[x]$、$M=A$、$N=(x)$、$I=(x)$ 中，$I^nN=(x^{n+1})$，而 $J_n=(x^n)$ 对 $n\ge1$ 成立。此处差一阶，并不表示两种完备化有不同结果。

**定理 32.1（Artin–Rees）。** 存在整数 $c\ge0$，对所有 $n\ge c$，
$$
 J_n=I^{n-c}J_c .
\tag{32.1}
$$
特别地，对每个 $n\ge0$，
$$
 J_{n+c}\subseteq I^n N\subseteq J_n .
\tag{32.2}
$$

**证明。** 将次数用一个形式变量 $t$ 记账。普通 Rees 代数 $\mathcal R=\bigoplus_{n\ge0}I^nt^n$ 由有限生成元 $a_1t,\ldots,a_st$ 在 $A$ 上生成，故是有限元多项式环的商，因而 Noether。Rees 模 $\mathcal R(M)=\bigoplus_{n\ge0}I^nM t^n$ 在 $\mathcal R$ 上由 $M$ 在零次的有限生成元生成。过滤 $J_n$ 给出它的分次子模 $\bigoplus_{n\ge0}J_n t^n$：$I^a J_n\subseteq J_{n+a}$ 保证对作用封闭。这个子模有限生成；把生成元拆成有限多个齐次分量，仍是同一子模的一组生成元。调到次数 $d_\ell$ 的生成元写作 $v_\ell t^{d_\ell}$，取 $c$ 不小于所有 $d_\ell$，零子模时取 $c=0$。对 $n\ge c$，取生成关系的第 $n$ 次分量，
$$
 J_n=\sum_\ell I^{n-d_\ell}v_\ell
     =I^{n-c}\sum_\ell I^{c-d_\ell}v_\ell
     =I^{n-c}J_c.
$$
第一条包含来自 $J_{n+c}=I^nJ_c\subseteq I^nN$，第二条包含直接来自 $N\subseteq M$。

比如 $N=(x^3)\subseteq k[x]=M$、$I=(x)$ 时，$J_n=(x^{\max(n,3)})$。可以取 $c=3$：从第 3 阶起每升一阶就再乘一个 $x$。若声称 $c=1$，用 $n=3$ 就会得到 $(x^5)=(x^3)$ 的错式；固定差值不是任意可选。

## 32.2　逆极限如何同时保住三个位置

定义 $I$ 进完备化
$$
 \widehat M=\varprojlim_{n\ge1} M/I^nM.
$$
元素是每一阶的同余类组成的兼容列，兼容指降到更低阶时必须是先前的同余类。两种过滤满足式（32.2），所以
$$
 \varprojlim_n N/I^nN \ \cong\ \varprojlim_n N/J_n.
\tag{32.3}
$$
正向在每一阶把同余类按 $I^nN\subseteq J_n$ 投下去；反向要用第 $n+c$ 阶的同余类投到第 $n$ 阶 $N/I^nN$。两个复合都回到同一份兼容列，因为从 $n+c$ 降回 $n$ 正是原来的过渡映射。这里需要的是固定差保证两种过滤互相足够深，而不是逐阶相等。

**定理 32.2（有限模的完备正合）。** 若 $0\to N\to M\to P\to0$ 是有限 $A$ 模的短正合列，则
$$
 0\longrightarrow\widehat N\longrightarrow\widehat M
  \longrightarrow\widehat P\longrightarrow0
\tag{32.4}
$$
正合。

**证明。** 用包含把 $N$ 识别为 $M$ 的子模。对每个 $n$，正确的有限阶短正合列是
$$
 0\longrightarrow N/J_n\longrightarrow M/I^nM
  \longrightarrow P/I^nP\longrightarrow0 .
$$
因为 $I^nM$ 在 $P$ 中的像为 $I^nP$，中间的核是 $(N+I^nM)/I^nM$，正好是 $N/J_n$ 的自然像。兼容列逐项检查即知逆极限保住左边的单射和中间的核：若每个中间分量都在左侧像里，其唯一的左侧原像也自动相容。

右边的满射需要实际选一份兼容提升。给定 $(p_n)_n\in\widehat P$，先提升 $p_1$ 为 $m_1$；已选出 $m_n$ 后，随意把 $p_{n+1}$ 提升为 $\widetilde m_{n+1}$。降到第 $n$ 阶后，$\widetilde m_{n+1}$ 与 $m_n$ 的差在 $N/J_n$ 中。由于 $J_{n+1}\subseteq J_n$，这个差能提升到 $N/J_{n+1}$；从 $\widetilde m_{n+1}$ 中减掉该左侧元素，就得到和 $m_n$ 兼容的新 $m_{n+1}$。这样得到中间的兼容列，提升了原来的 $(p_n)_n$。最后用式（32.3）识别逆极限中正确的左项，得到式（32.4）。

任意逆极限不必保满射。这次能做成，是因为每一级「需要补的差」都来自左项，而左项的过渡映射是满射。只说「逐级都能提升」不够；所选提升还必须相容。

## 32.3　哪些元素在所有阶都消失

**推论 32.3（Krull 交定理的 Jacobson 根形式）。** 若 $I\subseteq\operatorname{Jac}(A)$，则对任意有限 $A$ 模 $M$，有 $\bigcap_{n\ge1}I^nM=0$。因此自然映射 $M\to\widehat M$ 单射。

**证明。** 令 $N=\bigcap_{n\ge1}I^nM$。它在 Noether 环上的有限模内，故有限生成。它对所有 $n$ 都有 $J_n=N$；在式（32.1）中取 $n=c+1$，得到 $N=IN$。由 Nakayama 引理的 Jacobson 根形式知 $N=0$：选取 $N$ 的有限生成元列向量 $\mathbf v$，因为 $N=IN$，有 $\mathbf v=D\mathbf v$，其中矩阵 $D$ 的系数均在 $I$ 中。乘伴随矩阵便知 $\det(1-D)$ 消去各生成元。这个行列式模 $I$ 等于 $1$，故不在任何极大理想内，是单位，于是全部生成元为零。自然映射的核正是各阶 $I^nM$ 的交，所以单射。

Noether 假设在 Rees 子模有限生成处使用，$M$ 的有限生成性也不能任意删掉。譬如 $A=k[x]$ 中 $A\subset A[x^{-1}]$ 是单射，但右侧乘 $x$ 可逆，其 $(x)$ 进完备化为零，左侧完备化却是 $k[[x]]$。这里子模自身的幂过滤依然能识别系数，而大模诱导的过滤已经看不见任何系数。

延伸阅读：[Stacks Project，Artin–Rees 引理与 Krull 交](https://stacks.math.columbia.edu/tag/00IJ)。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 在 $A=k[x]$ 取 $I=(x)$、$M=A$、$N=(x^s)$，其中 $s\ge1$。算出 $J_n$ 与 $I^nN$，证明式（32.1）可取的最小 $c$ 是 $s$，并确定 $\widehat N$ 在 $\widehat M$ 中的像。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 若 $I^dM=0$，证明 $M\to\widehat M$ 是同构。再设 $0\to N\to M\to P\to0$，说明此时完备正合性不需要先证明 Artin–Rees。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 取 $A=k[x]$、$N=A\subseteq M=A[x^{-1}]$，令 $P=M/N$。对 $I=(x)$ 分别计算三项完备化，并指出式（32.2）在哪里失效。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 取 $A=\mathbb Q[x]$，$M=A^2$，$N=A(1,0)$，$P=A$ 为第二坐标的商。已把 $p_1=1\bmod x$ 提升为 $(2,1)$，对 $p_2=1+x\bmod x^2$ 先试提升 $(3+x,1+x)$。按定理 32.2 的方法纠正它，并给出另一个也可用的纠正结果。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 取 $A=k\times k$、$I=k\times0$ 和 $M=A$。计算 $\bigcap_n I^nM,\widehat M$ 及自然映射的核，指出推论 32.3 的哪个前提失败。

</div>

[核对本章题解](SOLUTIONS.md#第三十二章)
