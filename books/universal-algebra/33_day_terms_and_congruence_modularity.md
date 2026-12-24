# 第三十三章　Day 项与同余模性：把绕远的同余路径拉回指定块内

两个相等关系交在一起，就是同时要求两种相等；它们的并却通常不传递，须把所有交替走法补齐才得到并同余。麻烦在于，起点和终点虽然在指定的同余块里，这些走法中间却可以离开。模律告诉我们，在其中一种走法已被指定同余容纳时，可以把另一种走法也拉回块内，从而不必穿过无关的同余类。本章先用自由代数找出完成这件事的有限项列，再反过来用项列处理任意长的路径。关键不在于展开一条无限的等式，而在于找到一种可以重复的三段折叠。

## 33.1 看似只少一个条件的格律

设 $\operatorname{Con}\mathbf A$ 为代数的同余格，交记为 $\wedge$，格的并记为 $\vee$。所谓同余模性，是当 $\gamma\le\alpha$ 时有

$$
 \alpha\wedge(\beta\vee\gamma)=(\alpha\wedge\beta)\vee\gamma.
$$

右边永远包含于左边；真正要做的是相反包含。区别于分配律，这里必须有 $\gamma\le\alpha$，且右边已经利用该假设将 $\alpha\wedge\gamma$ 写成 $\gamma$。下文说一个等式类是同余模的，指其**每一个代数**的同余格均满足该条件。

**定义（Day 项）。** 一列四元项 $m_0,\ldots,m_N$ 在等式类中满足

$$
 \begin{aligned}
 m_0(x,y,z,u)&\approx x,&m_N(x,y,z,u)&\approx u,\\
 m_i(x,y,y,x)&\approx x &&(0\le i\le N),\\
 m_i(x,x,z,z)&\approx m_{i+1}(x,x,z,z) &&(i<N,\ i\text{ 偶}),\\
 m_i(x,y,y,u)&\approx m_{i+1}(x,y,y,u) &&(i<N,\ i\text{ 奇}),
 \end{aligned}
$$

便称为一列 Day 项。交替等式分别对应「第一、第二输入合并且第三、第四合并」和「中间两输入合并」；而第二行约束项值留在同一个大同余块内。

## 33.2 模律怎样在自由代数中产生项列

**定理（Day 判据）。** 一个等式类同余模，当且仅当它有一列 Day 项。

先证必要性。取该等式类的四生成元[自由代数](04_free_term_algebras.md) $\mathbf F(x,y,z,u)$，定义

$$
 \alpha=\operatorname{Cg}((x,u),(y,z)),\qquad
 \beta=\operatorname{Cg}((x,y),(z,u)),\qquad
 \gamma=\operatorname{Cg}(y,z).
$$

$\operatorname{Cg}$ 表示由给定点对生成的最小同余。显然 $\gamma\le\alpha$，同时 $x\,\beta\,y\,\gamma\,z\,\beta\,u$ 且 $x\,\alpha\,u$。用模律，$(x,u)\in(\alpha\wedge\beta)\vee\gamma$。因此可在自由代数中用一条交替的有限路径连住 $x,u$，偶数步用 $\alpha\wedge\beta$，奇数步用 $\gamma$；必要时插入相等的点作空步。把每个点代表成四元项 $m_i$。每个点都与 $x$ 模 $\alpha$ 相同，因为这两种步都包含于 $\alpha$。

在自由代数里识别若干对生成元，相应商就是以每个识别类作一个生成元的自由代数。这来自自由性：任何对各识别类赋值的同态都恰好是原自由代数中使指定对取同值的同态，故经此商唯一分解。从 $\alpha$ 商读出 $m_i(x,y,y,x)\approx x$，从 $\beta$ 商读出偶数步恒等式，从 $\gamma$ 商读出奇数步恒等式。由于比较的是自由代数中的元素，这些是整个等式类的等式，而不是某一组特殊赋值下的巧合。

## 33.3 三段折叠可以反复使用

现有 Day 项，给定一个代数中的同余 $\gamma\le\alpha$ 与 $\beta$，令 $\eta=(\alpha\wedge\beta)\vee\gamma$。从兼容关系 $R_0=\beta$ 出发，递归取

$$
 R_{j+1}=R_j\circ\gamma\circ R_j,
$$

其中按实际走过的顺序读关系复合。每个 $R_j$ 都自反、对称，并被所有基本运算保持：多个关系链的见证逐坐标代入运算即可。序列递增，其并含 $\beta,\gamma$，还因 $R_j\circ R_j\subseteq R_{j+1}$ 而传递；同一有限元运算的有限条输入关系也总能放在同一个 $R_j$ 里。因此 $\bigcup_jR_j$ 是同余，且恰为 $\beta\vee\gamma$。

归纳证明 $\alpha\cap R_j\subseteq\eta$。当 $j=0$ 显然。若有 $a\,R_j\,b\,\gamma\,c\,R_j\,d$ 且 $a\,\alpha\,d$，考察 $v_i=m_i(a,b,c,d)$。因为 $b\,\alpha\,c$，且 $a\,\alpha\,d$，每个 $v_i$ 都与 $m_i(a,b,b,a)=a$ 模 $\alpha$ 相同。

- 若 $i$ 偶，通过中点 $m_i(a,a,d,d)=m_{i+1}(a,a,d,d)$ 从 $v_i$ 走到 $v_{i+1}$，前后各一步 $R_j$。这个中点也与 $a$ 模 $\alpha$ 同类，因为四个输入都在 $a$ 的 $\alpha$ 类中。两步都落在 $\alpha\cap R_j$，由归纳可放进 $\eta$。这里不能直接把两步缩成一步 $R_j$，因为 $R_j$ 未必传递。
- 若 $i$ 奇，通过中点 $m_i(a,b,b,d)=m_{i+1}(a,b,b,d)$ 走两步 $\gamma$，同样在 $\eta$ 中。

由 $v_0=a,v_N=d$ 得 $(a,d)\in\eta$。归纳与取并给出 $\alpha\wedge(\beta\vee\gamma)\le\eta$，完成充分性。

**例。** 有 Mal'cev 项 $p$ 的等式类，可取 $m_0=x$、$m_1=p(y,z,u)$、$m_2=u$。偶数步用 $p(x,z,z)\approx x$，奇数步用 $p(y,y,u)\approx u$，而 $p(y,y,x)\approx x$ 让中间项留在块内。故群、模等熟悉的例子自动满足同余模性，但不因此满足同余分配律。

## 习题

<div data-mb-exercise="ch33-ex01">

若一个代数的同余两两置换，用关系复合而不是 Day 项，直接证明其同余格模律。

</div>

<div data-mb-exercise="ch33-ex02">

给定三元多数项 $M$，用 $M(x,y,u)$、$M(x,z,u)$ 串在 $x,u$ 之间，逐条验证这四项是一列 Day 项。

</div>

<div data-mb-exercise="ch33-ex03">

证明每个 Day 项满足 $m_i(x,x,x,x)\approx x$。若等式类含有一个底集至少有两个元素的代数，说明 Day 项列不能只有一项或两项。

</div>

<div data-mb-exercise="ch33-ex04">

在四生成元自由代数 $\mathbf F(x,y,z,u)$ 中，用自由性说明由点对 $(x,u),(y,z)$ 生成的同余，正是将 $u$ 换成 $x$、$z$ 换成 $y$ 的代换同态的核。

</div>

<div data-mb-exercise="ch33-ex05">

设 $R_0=\beta$、$R_{j+1}=R_j\circ\gamma\circ R_j$。证明 $R_j$ 可由交替的 $2^j$ 个 $\beta$ 步与 $2^j-1$ 个 $\gamma$ 步表示，允许其中某些步是相等。若给定一条有五个 $\beta$ 步（中间夹四个 $\gamma$ 步）的交替路径，给出可容纳它的一个 $j$。

</div>
