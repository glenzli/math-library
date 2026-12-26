# 第二章　用秩比较辨认主双边理想与单商

有界秩理想不是超积里最大的真双边理想。例如阶数为 $i^2$ 时，取各层秩为 $i$ 的投影：它的秩无界，却只占单位秩的 $1/i$。要判断一个元素能否由另一个生成，关键不是两者各自是否趋于无穷，而是前者的秩能否被后者秩的某个固定整数倍控制。 先在单个矩阵环里证明秩界不只是必要条件：一张秩较大的矩阵，可以按对角标准形拆成指定数目的小秩矩阵。正是这个构造把每层的秩比较变成超积中的理想包含。

## 2.1　有限矩阵中，秩就是最少项数的判据

**引理 2.1.** 设 $B,C\in M_n(k)$，$k$ 为域，$m\ge1$。存在同阶矩阵 $U_j,V_j$ 使 $C=\sum_{j=1}^m U_j B V_j$，当且仅当
$$
\operatorname{rank} C\le m\operatorname{rank} B.
$$

**证明.** 必要性来自乘积的秩界与和的秩界。为证充分性，先看 $D_s=\operatorname{diag}(I_s,0)$。若 $C$ 的秩 $s$ 不超过 $B$ 的秩 $r$，用可逆矩阵写 $P_B B Q_B=D_r$、$P_C C Q_C=D_s$。由 $D_sD_rD_s=D_s$，有
$$
C=(P_C^{-1}D_sP_B) B (Q_BD_sQ_C^{-1}).
$$
若 $0<r<s\le mr$，把 $D_s$ 的 $s$ 个对角一分成至多 $m$ 组，每组不超过 $r$ 个。将它们放回 $C=P_C^{-1}D_sQ_C^{-1}$ 得到至多 $m$ 个秩不超过 $r$ 的和项，各项都可按刚才的办法写成 $U_j B V_j$。不足 $m$ 项补零即可。若 $r=0$，所给不等式强迫 $C=0$，用全零系数即得结论。

## 2.2　超积中只接受同一个倍数

延续第一章的记号，并将 $\langle a\rangle$ 定义为 $a$ 在 $R$ 中生成的双边理想。因为有单位，$\langle a\rangle$ 正是所有有限和 $\sum_j u_j a v_j$ 所成的集合，无须让生成项无穷求和。

**定理 2.2（主双边理想）。** 对 $a=[A_i]$、$b=[B_i]$，有
$$
b\in\langle a\rangle
\quad\Longleftrightarrow\quad
\exists m\ge1\quad
\{i:\operatorname{rank} B_i\le m\operatorname{rank} A_i\}\in\mathcal U .
$$

**证明.** 一份环内有限和的等式在大集合上变成对应坐标等式，应用引理 2.1 得右边。反之，固定右边给定的同一个 $m$，对大集合中的每个坐标应用引理 2.1，各选 $m$ 对矩阵；其余坐标把这些矩阵填零。按项收集超积类，在 $R$ 中即得到长度为 $m$ 的等式。若只有每个坐标各自选得到一个项数，不能按这个方法收集，因超积环中没有可变长度的单个和式。

**推论 2.3（双边理想可比较）。** $R$ 的双边理想按包含线性排序，且 $J_{\mathrm{bd}}=\langle e\rangle$。

**证明.** 对任意 $a,b$，比较相应坐标秩。集合 $\{\operatorname{rank} A_i\le\operatorname{rank} B_i\}$ 或其补集是大的；定理 2.2 取 $m=1$ 得 $\langle a\rangle\subseteq\langle b\rangle$ 或反向。若两个双边理想彼此都不包含，各取一个不在对方理想中的元素，得到两个按包含不可比较的主双边理想，矛盾。最后 $e$ 处处秩一，定理 2.2 对 $\langle e\rangle$ 的描述正是统一有界秩。

例如 $n_i=i^4$，取秩 $i^2$ 与 $i^3$ 的对角投影类 $p,q$。前者的秩处处不超过后者，所以 $\langle p\rangle\subseteq\langle q\rangle$。对任意固定 $m$，在 $i>m$ 时 $i^3>mi^2$，故 $q\notin\langle p\rangle$。二者都不是有界秩；用同一个“无界”来描述这两列会遗漏严格包含。

## 2.3　相对秩趋于零给出一个单商

定义
$$
J_0=\left\{[A_i]:
\text{对每个实数 }\varepsilon>0,\;
\{i:\operatorname{rank} A_i<\varepsilon n_i\}\in\mathcal U
\right\}.
$$
定义只比较相对秩，无须假设沿普通指标取极限存在。 若改换代表，两列在某个大集合上相等；对每个误差界，将其对应的大集合与相等集合取交。因此定义与代表选择无关。

**定理 2.4（唯一极大双边理想）。** $J_0$ 是 $R$ 唯一的极大双边理想，故 $R/J_0$ 为单环。若 $n_i$ 沿 $\mathcal U$ 无界，则 $J_{\mathrm{bd}}\subsetneq J_0$。

**证明.** 加法用 $\varepsilon/2$ 对两项分别取大集合，取交后用秩的次可加性；左右乘不增加秩，负号不改秩。故 $J_0$ 是双边理想，且单位的相对秩恒为一，不在其中。若 $a=[A_i]\notin J_0$，就有 $\varepsilon>0$ 使 $S=\{i:\operatorname{rank} A_i\ge\varepsilon n_i\}$ 为大集合。取正整数 $m$ 满足 $m\varepsilon\ge1$；在 $S$ 上有 $n_i\le m\operatorname{rank} A_i$。由定理 2.2，$1\in\langle a\rangle$。任何含 $J_0$ 之外元素的双边理想都是全环，因此 $J_0$ 是唯一极大双边理想，商非零且没有其他双边理想。

若阶数沿 $\mathcal U$ 无界，固定的秩上界除以 $n_i$ 给出任意小的相对秩，故 $J_{\mathrm{bd}}\subseteq J_0$。在每层取秩 $\lfloor\sqrt{n_i}\rfloor$ 的对角投影。这些秩沿 $\mathcal U$ 无界，但相对秩不超过 $1/\sqrt{n_i}$，所以其类在 $J_0$ 中而不在 $J_{\mathrm{bd}}$ 中。反之，若阶数在大集合上是固定的 $n$，取 $\varepsilon=1/n$ 可见 $J_0=0$，与第一章的固定阶数单环结论一致。

这里的“唯一”限定在**极大双边理想**，不是在说所有非单位都在 $J_0$。例如每层取秩 $\lfloor n_i/2\rfloor$ 的投影；若阶数沿 $\mathcal U$ 无界，其像在 $R/J_0$ 中是不同于零和单位的幂等元。因此单商一般仍不是除环。

## 习题

<div data-mb-exercise="ch02-ex01">

**2.1.** 设 $n_i=i^3$。取对角投影类 $p,q,s$，各层秩分别是 $i,\min(2i,i^3),i^2$。证明 $\langle p\rangle=\langle q\rangle\subsetneq\langle s\rangle\subseteq J_0$。

</div>

<div data-mb-exercise="ch02-ex02">

**2.2.** 若 $a,b$ 非零，写出 $\langle a\rangle=\langle b\rangle$ 的双向秩界，并证明可在一个大集合上使用同一个正整数界。若其中一个为零，何时等式成立？

</div>

<div data-mb-exercise="ch02-ex03">

**2.3.** 利用 $J_{\mathrm{bd}}\subsetneq J_0$ 证明阶数沿 $\mathcal U$ 无界时 $R/J_{\mathrm{bd}}$ 不是单环；再给出该商一个非零且不同于单位的幂等元，说明“非零”与“不是单位”各需要哪条秩估计。

</div>

<div data-mb-exercise="ch02-ex04">

**2.4.** 若两列矩阵 $A_i,B_i$ 对应同一个 $R/J_0$ 元素，证明对每个 $\delta>0$，两列相对秩相差小于 $\delta$ 的指标集合是大的。若两列相对秩都有普通实数极限，证明两极限相等。

</div>

<div data-mb-exercise="ch02-ex05">

**2.5.** 取 $n_i=i$，令 $p_i=\operatorname{diag}(I_{i-1},0)$。证明 $p=[p_i]$ 在 $R$ 中不是单位，甚至不等于 $1$，而它在 $R/J_0$ 中等于单位。推广：$[A_i]$ 在 $R$ 中可逆当且仅当可逆坐标构成大集合。

</div>
