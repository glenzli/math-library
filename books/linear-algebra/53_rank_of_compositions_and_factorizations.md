# 第五十三章　复合映射的秩与满秩分解：经过中间空间时会损失多少维

消元能算出单个矩阵的秩，但两个矩阵相乘时，秩的变化并不由这两个秩单独决定：前一个映射送出的像空间还可能落入后一个映射的核。这个重叠给出了复合映射秩的精确公式，并导出 Sylvester 与 Frobenius 秩不等式。本章进一步解释这些界何时能取到，最后证明每个秩为 $r$ 的矩阵都能经过一个恰为 $r$ 维的中间空间分解，而且这种最小分解的自由度只有中间坐标的换基。

## 53.1 复合秩的精确损失公式

固定底域 $\mathbb F=\mathbb R$ 或 $\mathbb C$，所有空间均为有限维。设 $B:U\to V$、$A:V\to W$ 是线性映射，记
$$
b=\operatorname{rank}B,\qquad
a=\operatorname{rank}A,\qquad n=\dim V.
$$
复合映射 $AB=A\circ B$ 先作用 $B$、后作用 $A$。由于先后的定义域不同，这里的中间空间固定为 $V$，后面的维数公式均在这一空间中计算。

**定理 53.1（复合秩的损失）。** 有
$$
\operatorname{rank}(AB)
=b-\dim\bigl(\operatorname{ran}B\cap\ker A\bigr). \tag{53.1}
$$

**证明。** 将 $A$ 的定义域限制到 $\operatorname{ran}B$ 上。这个限制的像正是 $\operatorname{ran}(AB)$：所有 $ABu$ 均是对某个 $Bu$ 作用 $A$ 的结果，反过来 $\operatorname{ran}B$ 中任一向量均等于某个 $Bu$。限制映射的核是 $\operatorname{ran}B\cap\ker A$。应用秩–零度定理即得 (53.1)。$\square$

例如在 $\mathbb R^3$ 取 $B=\operatorname{diag}(1,1,0)$，其像为 $\operatorname{span}(e_1,e_2)$。令 $A=\operatorname{diag}(1,0,1)$，则 $\ker A=\operatorname{span}(e_2)$，两矩阵均秩二，但其乘积秩为 $2-1=1$。若改取 $A'=B$，则 $\ker A'=\operatorname{span}(e_3)$，与 $\operatorname{ran}B$ 相交只有零向量，所以乘积秩仍为二。这说明仅知道两个秩并不足以判断乘积的秩。

## 53.2 Sylvester 秩界、等号与实现

**推论 53.2（Sylvester 秩不等式）。** 在上述设定下，
$$
\max(0,a+b-n)\le \operatorname{rank}(AB)\le\min(a,b).
\tag{53.2}
$$

**证明。** 由 (53.1)，复合秩不超过 $b$，又因 $\operatorname{ran}(AB)\subseteq\operatorname{ran}A$，不超过 $a$。因为 $\dim\ker A=n-a$，损失项 $\dim(\operatorname{ran}B\cap\ker A)$ 不超过 $n-a$，故复合秩至少为 $a+b-n$。秩必非负，得到所示双边界。$\square$

等号可以用子空间相交关系准确描述：
- $\operatorname{rank}(AB)=b$ 当且仅当 $\operatorname{ran}B\cap\ker A=\{0\}$；
- $\operatorname{rank}(AB)=a$ 当且仅当 $\operatorname{ran}B+\ker A=V$。事实上，$\operatorname{ran}(AB)=\operatorname{ran}A$ 等价于每个 $v\in V$ 都存在 $w\in\operatorname{ran}B$ 使 $Av=Aw$，即 $v-w\in\ker A$；
- 若 $a+b\ge n$，则 $\operatorname{rank}(AB)=a+b-n$ 当且仅当 $\ker A\subseteq\operatorname{ran}B$；
- 若 $a+b\le n$，则 $\operatorname{rank}(AB)=0$ 当且仅当 $\operatorname{ran}B\subseteq\ker A$。

在临界情形 $a+b=n$，下界为零而两个包含条件等价，因为两个子空间同维。

**命题 53.3（秩界之间每个整数都可实现）。** 固定任意秩为 $a$ 的映射 $A:V\to W$，并固定整数 $b$ 满足 $0\le b\le\min(\dim U,n)$。对每个整数 $s$ 满足
$$
\max(0,a+b-n)\le s\le\min(a,b),
$$
存在秩为 $b$ 的 $B:U\to V$，使 $\operatorname{rank}(AB)=s$。

**证明。** 选 $\ker A$ 的一个补空间 $L$，即 $V=\ker A\oplus L$。其维数为 $a$，$A|_L$ 单射。由对 $s$ 的限制可知 $0\le s\le a$，$0\le b-s\le n-a$。所以能从 $L$ 中选一个 $s$ 维子空间 $L_s$，从 $\ker A$ 中选一个 $(b-s)$ 维子空间 $K_{b-s}$。令 $M=L_s\oplus K_{b-s}$，则 $\dim M=b$，$M\cap\ker A=K_{b-s}$。又因 $\dim U\ge b$，可选从 $U$ 到 $M$ 的满射再接入 $V$，得到像为 $M$ 的 $B$。由 (53.1)，复合秩为 $b-(b-s)=s$。$\square$

因此两个矩阵的已知大小与秩，除了 (53.2) 的限制，并不进一步排除区间内任何整数。这一点很重要：严格更强的界必须利用两者的相对位置或其他结构。

## 53.3 三个因子：Frobenius 秩不等式

设 $C:T\to U$、$B:U\to V$、$A:V\to W$。在计算 $AB$ 和 $ABC$ 的秩损失时，后两个像 $\operatorname{ran}B$、$\operatorname{ran}(BC)$ 均位于 $V$，且后者包含于前者。

**定理 53.4（Frobenius 秩不等式）。** 有
$$
\operatorname{rank}(ABC)+\operatorname{rank}B
\ge \operatorname{rank}(AB)+\operatorname{rank}(BC). \tag{53.3}
$$

**证明。** 分别将 (53.1) 用于 $A,B$ 和 $A,BC$，得到
$$
\begin{aligned}
\operatorname{rank}B-\operatorname{rank}(AB)
&=\dim(\operatorname{ran}B\cap\ker A),\\
\operatorname{rank}(BC)-\operatorname{rank}(ABC)
&=\dim(\operatorname{ran}(BC)\cap\ker A).
\end{aligned}
$$
第二行右边的空间包含于第一行右边的空间，故第二行的维数不超过第一行。移项即得 (53.3)。$\square$

更精确地，两边之差恰是
$$
\dim(\operatorname{ran}B\cap\ker A)
-\dim(\operatorname{ran}(BC)\cap\ker A).
$$
因此等号成立当且仅当这两个交空间相等（它们已经有包含关系）。例如若 $C$ 满射，则 $\operatorname{ran}(BC)=\operatorname{ran}B$，等号必然成立；但等号并不要求 $C$ 满射。若 $\operatorname{ran}B\cap\ker A=0$，等号也必然成立。

取 $B=I$，Frobenius 界就退化为 Sylvester 下界。若 $B$ 不满秩，它在三个因子中携带更多信息：前后复合分别已经舍弃的方向之间可能重叠，不能无条件把所有损失相加。

## 53.4 满秩分解与中间空间的最小维数

设 $M:\mathbb F^n\to\mathbb F^m$ 的秩为 $r$，先假设 $r>0$。我们希望把 $M$ 拆为两个较窄的矩阵，使第一步将输入压缩成 $r$ 个坐标，第二步从这些坐标重建输出。

**定理 53.5（满秩分解）。** 存在
$$
F\in\mathbb F^{m\times r},\qquad
G\in\mathbb F^{r\times n}
$$
满足 $M=FG$，且 $F$ 满列秩、$G$ 满行秩。这样的分解称为满秩分解。若另有满秩分解 $M=F'G'$（中间维数也为 $r$），则存在唯一可逆矩阵 $S\in\mathbb F^{r\times r}$，使
$$
F'=FS,\qquad G'=S^{-1}G.
$$

**证明。** 在 $\operatorname{ran}M$ 中选一组基向量，令 $F$ 的列是这组基。对 $M$ 的每一列，在该基中唯一展开并将所得坐标列放入 $G$。逐列即有 $M=FG$，且 $F$ 满列秩。因为 $F$ 是单射，
$$
r=\operatorname{rank}M=\operatorname{rank}G,
$$
所以 $G$ 满行秩。

若 $M=F'G'$ 是另一个满秩分解，则因 $G,G'$ 都满射，$\operatorname{ran}F=\operatorname{ran}M=\operatorname{ran}F'$。两组列各构成这个 $r$ 维空间的基，故存在唯一可逆换基矩阵 $S$ 使 $F'=FS$。由 $FG=F'G'=FSG'$，且 $F$ 单射，对每列消去左因子 $F$，得 $G=SG'$，即 $G'=S^{-1}G$。$\square$

若允许任意中间空间 $\mathbb F^k$ 分解成 $M=A_1B_1$，由复合秩上界 $r\le k$。故 $k=r$ 是最小可能中间维数。在 $r=0$ 时，$M$ 为零映射，可以经过零维空间分解（两个唯一合适的零映射）；这时也自然有最小中间维数零。该结论只是精确线性表示的维数下界，不讨论非线性或近似表示。

**例 53.6。** 取
$$
M=\begin{pmatrix}
1&0&1&3\\0&1&2&-1\\1&1&3&2
\end{pmatrix}.
$$
前两列线性独立，第三列等于第一列加两倍第二列，第四列等于三倍第一列减第二列。因此 $M$ 秩二，且满秩分解为
$$
M=
\begin{pmatrix}1&0\\0&1\\1&1\end{pmatrix}
\begin{pmatrix}1&0&1&3\\0&1&2&-1\end{pmatrix}.
$$
这个分解直接保留两种独立的输出方式，任何经过一维空间的线性分解都不可能还原原矩阵。

## 习题

<div data-mb-exercise="ch53-ex01">

**53.1** 取 $A=\operatorname{diag}(1,0,1)$ 和 $B=\begin{pmatrix}1&1&0\\1&0&1\\0&1&-1\end{pmatrix}$。求两个秩、$\operatorname{ran}B\cap\ker A$ 的维数及 $\operatorname{rank}(AB)$，核对式 (53.1)。

</div>

<div data-mb-exercise="ch53-ex02">

**53.2** 固定 $A=\operatorname{diag}(1,1,0,0)$，令 $B$ 为 $4\times4$ 的秩二矩阵。构造三个不同的 $B$，使 $\operatorname{rank}(AB)$ 分别为零、一、二，并说明三者均达到允许的秩值。

</div>

<div data-mb-exercise="ch53-ex03">

**53.3** 在 $\mathbb R^3$ 中取 $B=\operatorname{diag}(1,1,0)$、$A=\operatorname{diag}(1,0,1)$、$C=\operatorname{diag}(1,0,0)$，计算 Frobenius 界两侧；再把 $C$ 换成 $\operatorname{diag}(0,1,0)$，比较等号情况并用交空间解释。

</div>

<div data-mb-exercise="ch53-ex04">

**53.4** 计算 $M=\begin{pmatrix}1&2&0\\0&1&1\\1&3&1\end{pmatrix}$ 的秩，并选第一、第三列作基框构造满秩分解。解释为什么不能用两个经过一维空间的线性映射精确表示它。

</div>

<div data-mb-exercise="ch53-ex05">

**53.5** 在上一题的满秩分解 $M=FG$ 中，取 $S=\begin{pmatrix}1&1\\0&1\end{pmatrix}$。计算 $FS,S^{-1}G$ 并验证其乘积仍为 $M$，说明这个变化在数学上改变了什么、保留了什么。

</div>
