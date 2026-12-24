# 第四十九章　哪些框架商只要在紧元上列出等式

框架上的核能把一些不同元素视为同一个，却未必让原来的紧元仍是紧元。在无限链上，一个核可以不动任何有限阶段，只把有限阶段的并突然推到顶。这一跳跃看不见于原来的紧元表。恰好不允许这样的有向极限跳跃时，整个核才是一份分配格同余的理想扩张。证明中要分别计算原框架的并与固定点框架的并；把两者混成一项，恰会把所需的连续性提前假定。

## 49.1 保紧元与保有向并是同一条分界

沿用[第十三章](13_frame_nuclei_and_regular_opens.md)：框架核 $j:L\to L$ 单调、扩张、幂等，并保持有限交。令 $F=\operatorname{Fix}(j)$，以原序比较；其任意交是原框架中的交，其任意并是 $j(\bigvee_L S)$。商映射 $q:L\to F$ 取 $q(x)=j(x)$，是满的框架映射。特别地，对**固定**的 $y\in F$，有
$$
 q(x)\le_F y\quad\Longleftrightarrow\quad x\le_L y .
 \tag{49.1}
$$
只有 $y$ 已固定时才能用同一个 $y$ 作两边比较。“有限型核”在本章指保**非空有向并**的核，即在原格中 $j(\bigvee_L S)=\bigvee_L\{j(s):s\in S\}$，也就是 Scott 连续核。

**定理 49.1。** 若 $L$ 相干，则核 $j$ 有限型，当且仅当 $q$ 把 $L$ 的紧元送到 $F$ 的紧元。此时 $F$ 也相干，其紧元恰是这些像。

**证明。** 若 $j$ 有限型，对非空有向族 $S\subseteq F$，它的并 $\bigvee_L S$ 已是固定点，所以在 $F$ 中也用同一个并。设紧元 $k\in L$ 满足 $q(k)\le_F\bigvee_F S$。由 (49.1)，$k\le_L\bigvee_L S$，故在某个 $s\in S$ 下；再用 (49.1) 得 $q(k)\le_F s$。于是 $q(k)$ 在 $F$ 中紧。

反过来假定每个 $q(k)$ 都紧。取 $L$ 的非空有向族 $S$，定 $x=\bigvee_L S$。对每个紧元 $k\le_L j(x)$，由 (49.1) 和 $q$ 保并，
$$
 q(k)\le_F q(x)=\bigvee_{s\in S}^{F}q(s).
 \tag{49.2}
$$
右侧是一份有向并，故有某个 $s\in S$ 使 $q(k)\le_F q(s)$，即 $k\le_L j(s)$。$j(x)$ 是它下方全部紧元的并，于是 $j(x)\le_L\bigvee_{s\in S}^{L}j(s)$；反向由单调性。此时任一固定点 $y$ 是其下方原紧元的 $q$-像的有向并（对 $y$ 的紧元展开应用 $q$）。若 $y$ 在 $F$ 中紧，就被某个这样的像支配，故正是该像。它们的有限交与顶仍由 $q$ 保持的原紧元给出，所以 $F$ 相干。$\square$

## 49.2 在有界分配格上读出核

令 $p:D\to E$ 是满的有界分配格同态。由[第四十八章](48_coherent_frames_and_compact_generators.md)，$\widehat p(I)=\downarrow p[I]$ 是框架映射，其右伴随是取逆像 $J\mapsto p^{-1}[J]$：对任意固定的目标理想 $J$，有 $\widehat p(I)\subseteq J\iff I\subseteq p^{-1}[J]$。满射保证 $\widehat p(p^{-1}[J])=J$；对 $e\in J$ 取一个原像便给“$\supseteq$”。复合得到核
$$
 j_p(I)=p^{-1}[\widehat p(I)]
       =\{d\in D:\exists a\in I,\ p(d)\le p(a)\}.
 \tag{49.3}
$$
扩张由 $a=d$（$d\in I$）给出，幂等由上述复合恒等式给出，有限交由框架映射及右伴随的保交性给出。非空有向理想族取并时，式 (49.3) 的见证 $a$ 已在其中某一个理想中，所以 $j_p$ 有限型。固定点框架和 $\operatorname{Idl}(E)$ 由 $\widehat p$ 与逆像互相识别。

**定理 49.2。** $\operatorname{Idl}(D)$ 上有限型核与 $D$ 上有界分配格同余一一对应，且同余包含对应于核的逐点大小。具体地，对同余 $\theta$ 用商映射 $p_\theta:D\to D/\theta$ 代入 (49.3)；从核恢复同余则用
$$
 d\mathrel{\theta_j}a
 \quad\Longleftrightarrow\quad
 j(\downarrow d)=j(\downarrow a).
 \tag{49.4}
$$

**证明。** 对有限型核 $j$，由定理 49.1，$p:d\mapsto q(\downarrow d)$ 满射到 $K(F)$，并保持有界格运算。借助 (48.2) 的表示，固定点 $q(I)$ 恰对应目标理想 $\widehat p(I)$，因为两个框架映射在各主理想上相同。由 (49.1) 或右伴随的唯一性，嵌回原框架的固定点正是逆像理想，所以 $j$ 由 (49.3) 复得。$p$ 的同值关系就是 (49.4)，商 $D/\theta_j$ 与 $K(F)$ 同构。反向若从 $p_\theta$ 出发，主理想 $\downarrow d,\downarrow a$ 在 $\widehat p_\theta$ 下的像分别为 $\downarrow p_\theta(d),\downarrow p_\theta(a)$。这两个目标主理想相等恰当商元素 $p_\theta(d)=p_\theta(a)$；因 $\widehat p_\theta$ 在固定点上单射，(49.4) 复得 $\theta$。

若 $\theta\subseteq\eta$，在 $D/\theta$ 中 $[d]\le[a]$ 等价于 $[d\vee a]=[a]$，这一等式在更大的同余 $\eta$ 下仍成立。因此 (49.3) 给 $j_\theta\le j_\eta$。反过来，若 $j\le j'$，则 $j'(j(x))=j'(x)$：中间值介于 $j'(x)$ 与 $j'(j'(x))$ 之间，而这两者相等。故 (49.4) 中 $j$ 判为相等的两项，经 $j'$ 仍相等。$\square$

## 49.3 不加有限型条件会漏掉什么

取链格 $D=\mathbb N_0\cup\{\infty\}$。理想框架仍是一条链，除了所有主理想还多一个 $J=\mathbb N_0$。定义 $j(J)=D$，而对其余理想取 $j(I)=I$。这是单调、扩张、幂等的链上映射，自动保二元交，也固定顶，所以是核。但
$$
 j\!\left(\bigvee_{n\in\mathbb N_0}\downarrow n\right)=D
 \quad\ne\quad
 \bigvee_{n\in\mathbb N_0}j(\downarrow n)=J .
 \tag{49.5}
$$
此核在全部主理想上的取值与恒等核相同，仍不是恒等核；具体漏掉的就是这个有向并。甚至原来的紧顶 $D$ 在固定点框架里也变成不紧，因为在那里有限阶段的并已等于 $D$。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1** 取 $D=\{0<a<1\}$，令 $p:D\to\{0<1\}$ 把 $a$ 和 $0$ 都送到 $0$。逐一计算三个主理想在 (49.3) 下的像，检查哪个原紧元被并入固定点底元。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2** 对第四十八章习题 48.4 的限制映射 $p:\mathcal P(A)\to\mathcal P(B)$，证明
$$
 j_p(I)=\{d\subseteq A:d\cap B\in I\}.
$$
如果 $I=\downarrow a$，求 $j_p(I)$ 是哪个主理想。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3** 固定 $B\subsetneq C\subseteq A$，对限制到 $B,C$ 分别记核为 $j_B,j_C$。比较它们的逐点大小，并给一个理想使比较严格。不要把“保留更多坐标”与“核推得更远”混为一谈。

</div>

<div data-mb-exercise="ch49-ex04">

**49.4** 计算 (49.5) 的核的全部固定点和它们的紧元，说明为什么另一个核（恒等核）在同一原框架中却保紧顶。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5** 设 $j_1,j_2$ 都是有限型核，且在每个主理想上同值。证明它们处处相等，再用 (49.5) 说明去掉哪一条条件已足以使结论失效。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
