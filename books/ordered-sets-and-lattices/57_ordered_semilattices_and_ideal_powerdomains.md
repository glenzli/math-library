# 第五十七章　有限备选怎样长成能取有向极限的半格

上一章已看到，备选的并可以保序，却未必是序里的上确界。它还有一件更实用的事可以做：只要给定单个结果怎样映进目标半格，就能唯一决定所有有限备选的读数，再把这个读数扩展到有向增加的备选信息。要把两级扩展接好，关键是匹配关系必须覆盖左右两份有限清单，以及在取极限时必须把两边的见证带进同一个有向阶段。

## 57.1 先把左右备选排成同一张匹配表

记 $S(P)$ 为 $\mathcal F(P)$ 的 Egli–Milner 商，运算为 $[A]\oplus[B]=[A\cup B]$。这里的有序半格指一个偏序配备结合、交换、幂等且单调的二元运算；不假定运算给出底层序的上确界。对任意单调 $h:P\to M$，其中 $M$ 是有序半格，定义候选延拓
$$
\overline h([A])=\bigoplus_{a\in A}h(a).
$$
空集已被排除，求并不需要预先指定单位元。

**定理 57.1（有限自由性）。** 上式给出唯一保持半格运算的单调映射 $S(P)\to M$，在每个单点类上的值为 $h$。

**证明。** 若 $A\preceq_{\mathrm{EM}}B$，令 $E=\{(a,b)\in A\times B:a\le b\}$。两项覆盖条件正好说，向左投影覆盖 $A$，向右投影覆盖 $B$。此处固定了 $A,B$，遍历的是同一个有限配对表 $E$；没有把命题改成要求一一匹配。用结合、交换、幂等律去掉在不同配对中重复出现的值，再用逐项单调性，得
$$
\bigoplus_{a\in A}h(a)
=\bigoplus_{(a,b)\in E}h(a)
\ \le\
\bigoplus_{(a,b)\in E}h(b)
=\bigoplus_{b\in B}h(b).
$$
于是双向比较时等值，延拓在商上无歧义，而且保序。它保持并运算因为取并只会重复使用一些值，而重复不影响折叠。唯一性则因每一类都由有限个单点折叠生成。$\square$

如果只要求一侧覆盖，表里就可能完全没有某些目标的记录，或者完全没有某些来源的记录；上述两个等号不能同时得出。这就是这个证明非用双向条件不可的地方。

## 57.2 理想中的并不是取两个最大元素

设 $S=S(P)$。令 $\operatorname{Idl}(S)$ 为 $S$ 中非空、有向、下闭的子集，按包含排序；将单个 $a\in S$ 送到主理想 $\downarrow a$。这些理想的非空有向上确界是并集：下闭和非空显然，给并中的两点，先用指标的有向性把它们放进同一理想，再在该理想里取共同上界。为延拓备选运算，设
$$
I\widehat\oplus J=\downarrow\{a\oplus b:a\in I,\ b\in J\}.
$$
两理想的下闭并未保证有最大点，公式只取所有有限近似的合并再下闭。它非空；对两项见证分别在 $I,J$ 内取共同上界，运算单调性给出合并后的共同上界，所以仍有向。

**命题 57.2。** $\widehat\oplus$ 结合、交换、幂等，并且对 $\operatorname{Idl}(S)\times\operatorname{Idl}(S)$ 中的有向上确界联合 Scott 连续。它在主理想上满足 $\downarrow a\widehat\oplus\downarrow b=\downarrow(a\oplus b)$。

**证明。** 交换性直接。结合性中，先下闭再与另一侧元素运算，不会得到额外上方的点：若 $x\le a\oplus b$，则 $x\oplus c\le(a\oplus b)\oplus c$。反向可用 $a\oplus b$ 自己作见证；所以两边结合式都化为三项折叠的下闭包。幂等性一向用 $a=a\oplus a$；另一向若 $a,b\in I$，有向性给 $c\in I$ 且 $a,b\le c$，故 $a\oplus b\le c\oplus c=c$，下闭性使合并已在 $I$。主理想公式同理由单调性与顶点见证得出。

设 $(I_\lambda,J_\lambda)_{\lambda\in\Lambda}$ 在积序下有向。右边并集中的每项都属于合并两大并集后的理想；反过来，若 $a\in\bigcup_\lambda I_\lambda$、$b\in\bigcup_\lambda J_\lambda$，它们可能初次出现在不同指标。积序有向性提供一个同时包含两份见证的指标，故 $a\oplus b$ 已出现在某一阶段的合并。取下闭后得到
$$
\left(\bigcup_\lambda I_\lambda\right)\widehat\oplus
\left(\bigcup_\lambda J_\lambda\right)
=\bigcup_\lambda(I_\lambda\widehat\oplus J_\lambda).
$$
这正是联合连续性。$\square$

## 57.3 从有限备选到有向极限的唯一延拓

设 $D$ 是有向完备偏序，配有结合、交换、幂等、联合 Scott 连续的运算。对任意单调 $h:P\to D$，先由 57.1 得 $\overline h:S\to D$，再定义
$$
\widehat h(I)=\sup_{a\in I}\overline h(a).
$$
右端存在，因为 $I$ 有向且 $\overline h$ 单调。直接比较同一批像的上界，可知 $\widehat h$ 保持理想的有向并。又由联合连续性，
$$
\widehat h(I\widehat\oplus J)
=\sup_{a\in I,\,b\in J}\bigl(\overline h(a)\oplus\overline h(b)\bigr)
=\widehat h(I)\oplus\widehat h(J).
$$
第一个等号因为所有下闭后新增的元素都在一个生成元下方，取上确界不会改变；第二个等号中的 $(a,b)$ 作用在积有向集 $I\times J$ 上。每个理想又是其内部各主理想的有向并，故任何连续且保持运算的延拓，先在主理想上由有限自由性确定，再在余下理想上由有向连续性确定。由此得到唯一性。

这套代数做法与 [Plotkin 的幂域构造](https://doi.org/10.1137/0205035) 及 [Hennessy–Plotkin 的自由半格刻画](https://homepages.inf.ed.ac.uk/gdp/publications/Full_Abstr_Simp_Par_Prog.pdf) 同源。本章从普通偏序开始，只要求输入映射单调，不把原偏序已有的有向上确界强塞给单点映入。比如 $P=\omega+1$ 的自然数链有上确界 $\omega$，却有
$$
\bigcup_{n<\omega}\downarrow[\{n\}]\ \subsetneq\ \downarrow[\{\omega\}],
$$
因为右侧含 $[\{\omega\}]$，左侧不含。这说明“先忘掉旧的极限、由有限项重新生成”与“保留原有有向极限”需要不同的接口。

## 57.4 练习

<div data-mb-exercise="ch57-ex01">

**57.1** 在链 $0<1<2$ 上取 $A=\{0,1\}$ 与 $B=\{1,2\}$。列出定理 57.1 中的配对表 $E$，指出哪一侧的值发生重复，再说明为什么重复不妨碍单调延拓。

</div>

<div data-mb-exercise="ch57-ex02">

**57.2** 取两点反链 $P=\{a,b\}$。在 $S(P)$ 中给出一个非空下闭但不有向的集合 $L$，使公式 $L\widehat\oplus L$ 产生一个不属于 $L$ 的元素。这说明命题 57.2 的哪个假设确实用上了？

</div>

<div data-mb-exercise="ch57-ex03">

**57.3** 证明 $\operatorname{Idl}(S)$ 的紧元恰为主理想。若 $S$ 本身有限，说明为什么每个理想都是主理想，而理想完备化不额外增加对象。

</div>

<div data-mb-exercise="ch57-ex04">

**57.4** 在布尔链 $0<1$ 上把运算取为最小。取两个点 $(0,1),(1,0)$，比较先对每个坐标取上确界再运算、与先逐点运算再取上确界的结果。为何这不反驳联合 Scott 连续？

</div>

<div data-mb-exercise="ch57-ex05">

**57.5** 对 $P=\omega+1$，构造一个属于 $\downarrow[\{\omega\}]$ 却不属于 $\bigcup_{n<\omega}\downarrow[\{n\}]$ 的类，核对其不等式，并说明左侧的并为什么仍是个理想。

</div>
