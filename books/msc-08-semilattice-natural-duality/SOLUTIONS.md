# 习题解答

## 第一章

<div data-mb-solution="snd-sol-1-1" data-mb-for="snd-1-1">

**1.1** 由主理想表示，$\chi_0,\chi_a,\chi_1$ 在所给三个输入上的值依次为 $(0,1,1),(0,0,1),(0,0,0)$，顺序是 $\chi_1<\chi_a<\chi_0$。$e_S(a)$ 将 $\chi$ 送到 $\chi(a)$，在 $\{\chi_1,\chi_a\}$ 上为零，在 $\{\chi_0\}$ 上为一。前一集合是 $D(S)$ 内的主理想 $\downarrow\chi_a$。

</div>

<div data-mb-solution="snd-sol-1-2" data-mb-for="snd-1-2">

**1.2** $\rho_V$ 在空集上取零，且 $(U\cup W)\cap V$ 非空当且仅当两项中至少一项与 $V$ 相交，故保并。$\rho_{V\cup W}=\rho_V\vee\rho_W$，且 $\rho_\varnothing=0$，所以 $V\mapsto\rho_V$ 是同态。由单点探测，$\rho_V(\{i\})=1$ 当且仅当 $i\in V$，故单射。任何二值同态在每个 $U$ 上的值是其中单点读数的并，故取 $V$ 为读一的单点集合就恢复该映射，证明满射。$I$ 为空仅有一个子集与一个恒零读数，结论不变。零集为 $\mathcal P(I\setminus V)$，所以 $\rho_V=\chi_{I\setminus V}$；主理想顶元标号包含一次取补，产生反序。

</div>

<div data-mb-solution="snd-sol-1-3" data-mb-for="snd-1-3">

**1.3** 若 $h$ 单射，$h(s)\le h(t)$ 推出 $h(s\vee t)=h(t)$，继而 $s\vee t=t$，故它反映序。任取 $\chi_a\in D(S)$，$\chi_{h(a)}\circ h=\chi_a$，因为两者的零集条件分别为 $h(s)\le h(a)$ 与 $s\le a$；这给出延拓并证明 $D(h)$ 满射。反向若 $h(s)=h(t)$，则所有来自 $D(h)$ 的读数在 $s,t$ 处相同。$D(h)$ 满射时所有二值同态都如此，故二值同态分点给 $s=t$。

若 $h$ 满射，两个函数预合成后相同就本身相同，因此 $D(h)$ 单射。若 $D(h)$ 单射，对上一结论的「单射推出对偶满射」应用于 $D(h)$，得 $D(D(h))$ 满射。由两个求值同构与命题 1.5 的相容式，$h=e_T^{-1}\circ D(D(h))\circ e_S$ 满射。

</div>

<div data-mb-solution="snd-sol-1-4" data-mb-for="snd-1-4">

**1.4** $\{s:h(s)\le0\}=\{0,a\}$，所以 $h^\ast(0)=a$；$\{s:h(s)\le1\}=S$，所以 $h^\ast(1)=1$。由命题 1.5，$D(h)$ 发送 $\mathbf 2$ 上的读数 $\chi_0=\mathrm{id}_{\mathbf 2}$ 到 $S$ 上的 $\chi_a$，发送恒零读数 $\chi_1$ 到 $S$ 上的 $\chi_1$。$h^\ast$ 的输入零被送往 $a\ne0$，因此不保零；它是序右伴随，不必是带零并同态。

</div>

<div data-mb-solution="snd-sol-1-5" data-mb-for="snd-1-5">

**1.5** 关系像保空集和并。若 $V\subseteq J$，则 $(\rho_V\circ h)(U)=1$ 当且仅当存在 $j\in V$ 和 $i\in U$ 使 $(i,j)\in R$，也就是 $U$ 与 $W=\{i\in I:\exists j\in V,\ (i,j)\in R\}$ 有交。因此 $D(h)(\rho_V)=\rho_W$，$W$ 是转置关系下的像。在指定关系中，仅 $(2,q)$ 的第二分量为 $q$，故 $W=\{2\}$。

</div>

## 第二章

<div data-mb-solution="snd-sol-2-1" data-mb-for="snd-2-1">

**2.1** $S$ 上的读数 $\rho_V$ 只由 $V\subseteq\{a,b\}$ 决定，在 $S_0$ 上的值取决于 $a$ 是否在 $V$。恒零读数有 $V=\varnothing,\{b\}$ 两个延拓；读 $\{a\}$ 为一的读数有 $V=\{a\},\{a,b\}$ 两个延拓。定理 2.3 只需要限制映射 $r$ 满射，好在每个目标点取某个原像；纤维上的原像即使不唯一，$v$ 在它们上同值，因而 $v_0$ 良定义。

</div>

<div data-mb-solution="snd-sol-2-2" data-mb-for="snd-2-2">

**2.2** 紧性与引理 2.2 给出有限坐标集 $F$。有限投影 $\mathbf 2^{\mathbb N}\to\mathbf 2^F$ 满且保并、保零，故在纤维上常值的读数下传为带零并同态。将 $\mathbf 2^F$ 识别为 $\mathcal P(F)$，题 1.2 得到一个 $V\subseteq F$，下传函数是 $V$ 的相交检测。所以原函数只检测 $V$。用仅第 $n$ 位为一的序列比较能恢复 $n$ 是否属于 $V$，故与选择的 $F$ 无关且唯一。若恒零，任一单点序列都读零，因此 $V=\varnothing$。

</div>

<div data-mb-solution="snd-sol-2-3" data-mb-for="snd-2-3">

**2.3** 等价地，$X$ 是满足 $x_n\ge x_{n+1}$（$n\ge1$）的全部二值序列：在出现第一个零后不能再出现一，没有零则是全一。每个不等式是有限坐标上的闭条件，所以 $X$ 闭；含零且逐点最大值保持所有不等式。$X$ 是按包含排序的链。任一二值同态是保序、保零函数，反过来，在链中保序会保持二元最大值。如果有某个有限前缀读一，设 $k\ge1$ 为最早的长度，则函数正是读第 $k$ 个坐标；这些函数连续。若所有有限前缀读零，只可能恒零，或只在全一序列读一。后者在全一序列不连续，因为任何固定有限坐标的全一邻域都包含足够长但仍有限的前缀。故连续情形正是全部坐标读数和恒零。

</div>

<div data-mb-solution="snd-sol-2-4" data-mb-for="snd-2-4">

**2.4** 一个读数 $\chi$ 的两个分量是 $\alpha(s)=\chi(s,0)$、$\beta(t)=\chi(0,t)$，它们各是同态。由输入分解，$\chi(s,t)=\alpha(s)\vee\beta(t)$。反向用此式定义 $\chi$，直接取两个输入的并，借助 $\alpha,\beta$ 各自保并就得到它保并，零处也取零。两构造互逆，且与逐点并交换。正向的任意单坐标取值是对 $(s,0)$ 或 $(0,t)$ 的求值；反向在 $(s,t)$ 的取值是两个坐标求值的最大值。因积拓扑由坐标控制，双向均连续，并且即使任一个半格只有零元也成立。

</div>

<div data-mb-solution="snd-sol-2-5" data-mb-for="snd-2-5">

**2.5** 单射同态 $h$ 是到像的序嵌入，因为 $h(s)\le h(t)$ 推出 $h(s\vee t)=h(t)$。给定 $\chi\in D(S)$，记其零理想为 $J$。在 $T$ 中取 $K=\{y:\exists a\in J,\ y\le h(a)\}$；它含零、下闭。若 $y\le h(a)$、$z\le h(b)$ 且 $a,b\in J$，则 $y\vee z\le h(a\vee b)$，并且 $a\vee b\in J$，故 $K$ 对并封闭。若 $h(s)\in K$，取 $a\in J$ 使 $h(s)\le h(a)$；反映序给出 $s\le a$，从而 $s\in J$。反之 $s\in J$ 直接给 $h(s)\in K$。因此以 $K$ 为零集的二值同态 $\psi$ 有 $\psi\circ h=\chi$，证得满射。这个构造允许 $J$ 没有顶元。

</div>
