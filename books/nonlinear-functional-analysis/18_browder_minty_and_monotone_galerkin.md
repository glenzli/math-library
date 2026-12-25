# 第十八章　只知道非线性算子不逆向，怎样解任意给定的方程

对称正定矩阵的方程可以靠能量最小化求解；带有一个反对称部分后，原方程却未必还是某个标量能量的驻点。仍有一条有用信息：沿两个输入之差比较输出之差，配对不会变成负值。若离原点很远时输出还会把试探点推回受控范围，就可以先在有限维找解，再以这条比较不等式而不是伪造的能量函数传到极限。

## 18.1　从各方向的比较得到可过极限的连续性

设 $X$ 为实 Banach 空间，$X^*$ 为连续对偶，$\langle f,u\rangle=f(u)$。算子 $A:X\to X^*$ 称为单调的，若
$$
\langle Au-Av,u-v\rangle\ge0\qquad(u,v\in X).
$$
称它半连续于直线（hemicontinuous），若对任意 $u,h,v\in X$，$t\mapsto\langle A(u+th),v\rangle$ 在 $0$ 连续。以下还要求 $A$ 将有界集送到有界集，即共同有界的输入有共同的对偶范数上界。

**引理 18.1（强输入给逐点对偶连续）。** 若 $A$ 满足以上三条，$u_n\to u$ 于范数，则 $Au_n\to Au$ 于 $\sigma(X^*,X)$：对每个固定 $h\in X$，$\langle Au_n,h\rangle\to\langle Au,h\rangle$。

**证明。** 取 $t>0$，以 $u-th$ 与 $u_n$ 应用单调性：
$$
\langle Au_n,h\rangle
\ge \langle A(u-th),h\rangle-
t^{-1}\langle Au_n-A(u-th),u_n-u\rangle .
$$
固定 $t$ 时，末项因 $Au_n$ 有界和 $u_n-u\to0$ 而趋零。以 $u+th$ 代替 $u-th$，得到反方向的上界，其余项也趋零。于是
$$
\langle A(u-th),h\rangle\le\liminf_n\langle Au_n,h\rangle
\le\limsup_n\langle Au_n,h\rangle\le\langle A(u+th),h\rangle .
$$
令 $t\downarrow0$，两端由半连续性同趋于 $\langle Au,h\rangle$。这里并未从强输入推出输出的范数收敛，后面需要的正是逐个测试方向上的收敛。

## 18.2　有限维先找一个不再推动的点

**定理 18.2（Browder–Minty 的单值形式）。** 设 $X$ 可分且反身，$A:X\to X^*$ 单调、半连续于直线、在有界集上有界。若再有强制条件
$$
\lim_{\|u\|\to\infty}\frac{\langle Au,u\rangle}{\|u\|}=+\infty,
\tag{18.1}
$$
则对每个 $f\in X^*$，存在 $u\in X$ 使 $Au=f$。若 $A$ 严格单调，即不同的 $u,v$ 使单调不等式严格，则解唯一。

**证明。** 先取有限维子空间 $V$ 并任选欧氏内积。以它的 Riesz 对应把 $(Au-f)|_V$ 视为 $V$ 中的向量 $F_V(u)$，满足 $(F_V(u),v)_V=\langle Au-f,v\rangle$。引理 18.1 给每个坐标连续，故 $F_V$ 连续。取很大的欧氏半径 $R$，使球面上所有 $u$ 的 $X$ 范数都足够大，由有限维范数等价和 (18.1) 得 $(F_V(u),u)_V>0$。若闭球上没有零点，则 $u\mapsto-R F_V(u)/|F_V(u)|_V$ 是闭球到其球面的连续映射；[Brouwer 不动点定理](08_sperner_brouwer_and_schauder.md)给一个固定点，其位于球面且同 $F_V(u)$ 方向相反，矛盾。所以存在 $u_V\in V$ 使
$$
\langle Au_V-f,v\rangle=0\qquad(v\in V).
\tag{18.2}
$$
取 $v=u_V$，有 $\langle Au_V,u_V\rangle\le\|f\|\,\|u_V\|$，由 (18.1) 得一个不依赖 $V$ 的范数界。

接着用可分性取嵌套有限维子空间 $V_n$，其并在 $X$ 稠密。令 $u_n=u_{V_n}$。由反身性可取弱收敛子列。为交代这一步在当前条件下的依据，可用 Banach–Alaoglu：可分性使 $B_{X^*}$ 的弱星拓扑可度量，于是紧球有可数弱星稠密集。该集线性张成的范数闭包须是 $X^*$，否则 Hahn–Banach 会给一个非零 $X^{**}$ 元素在其上恒为零；由反身性它来自某个 $x\in X$，对弱星拓扑连续，故还在整个对偶球上为零，矛盾。于是 $X^*$ 也可分，在它的一列范数稠密测试上对有界 $u_n$ 对角取子列；由共同范数界，把标量极限延到全部 $X^*$。所得是 $X^{**}$ 中的一个有界线性泛函，反身性把它识别成 $u\in X$，故该子列弱趋于 $u$。

对固定 $v\in\bigcup_n V_n$，在足够大的 $n$ 可用 (18.2) 测试 $u_n-v$；单调性便给
$$
0\le\langle Au_n-Av,u_n-v\rangle=\langle f-Av,u_n-v\rangle.
\tag{18.3}
$$
取弱极限得 $\langle f-Av,u-v\rangle\ge0$。现在令 $v_j$ 在稠密并中范数趋于任意 $v\in X$；引理 18.1 给 $Av_j$ 对固定 $u-v$ 的配对收敛，而 $Av_j$ 有界使配对中的 $v_j-v$ 项趋零。因此该不等式对所有 $v\in X$ 成立。最后取 $v=u-th$，除以 $t>0$，再令 $t\downarrow0$，半连续性得 $\langle f-Au,h\rangle\ge0$。同时可用 $-h$，所以 $Au=f$。若另有 $Av=f$，则 $\langle Au-Av,u-v\rangle=0$，严格单调迫使 $u=v$。

有限维的防逃界、抽取弱极限、用固定比较点代替浮动非线性项是三件事。特别是 $u_n$ 弱趋于 $u$ 不给 $Au_n$ 的弱星极限必是 $Au$；式 (18.3) 正是避免这一无根据替换的步骤。下一章将用一个真实的梯度能量检查这些假设，也说明何时还能把弱极限升级为强极限。

## 18.3 在一般反身空间中同时满足所有检验

在可分空间里，可以用一个递增的试验空间序列逼近任意测试向量。一般反身空间里的每组有限测试也能用同一个先验界控制，于是可以把问题改写成弱紧球内的一族闭条件。

**定理 18.3（一般反身空间上的单调满射）。** 在定理 18.2 中只要求 $X$ 反身，其余算子假设保持。则对任何 $f\in X^*$ 仍有 $Au=f$ 的解，严格单调时解唯一。

**证明。** 固定 $f$。证明定理 18.2 时，每个有限维子空间 $V$ 上的方程 (18.2) 都有解 $u_V$。由 (18.1) 可以选同一个 $R>0$，使所有这些解都满足 $\|u_V\|\le R$。反身性给出闭球 $B_R$ 的弱紧性，见[《泛函分析》推论 23.3](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/23_banach_alaoglu_goldstine_and_reflexivity.md)。

对每个 $v\in X$，定义
$$
C_v=\{u\in B_R:\langle f-Av,u-v\rangle\ge0\}.
$$
因 $f-Av\in X^*$，$C_v$ 是弱闭的。对任意有限个 $v_1,\ldots,v_m$，令 $V$ 为它们的线性张成。相应 $u_V$ 属于 $B_R$，且 $u_V-v_i\in V$。用 (18.2) 和单调性得到
$$
\langle f-Av_i,u_V-v_i\rangle
=\langle Au_V-Av_i,u_V-v_i\rangle\ge0 .
$$
故每有限个 $C_v$ 都有公共点。由 $B_R$ 的弱紧性，全部 $C_v$ 的交非空。取其中一点 $u$，对 $v=u-th$ 的条件除以 $t>0$，再令 $t\downarrow0$，半连续性给 $\langle f-Au,h\rangle\ge0$。以 $-h$ 再用一次便取等，所以 $Au=f$。若有两个不同解，其单调配对等于零，因而严格单调时只能有一个解。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 在 $\mathbb R^2$ 令 $J(x,y)=(-y,x)$，$A=I+J$。验证定理的各条假设并显式求解 $Au=f$。解释严格单调为何没有迫使 $A$ 对称。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 在实线上取 $A(x)=x+\operatorname{sgn}x$（在零处令符号为零）。证明它严格单调且强制，却不能解 $Au=1/2$。指出失败的假设。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 以 $A(x)=\tanh x$ 为例，证明只保留单调性、半连续与有界集有界性，不能保证对任意给定 $f$ 有解。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 构造一个连续、单调、满足 (18.1) 的实函数，使方程 $Au=0$ 恰有整个 $[-1,1]$ 作为解集，并说明这与定理不冲突。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 已知 $Au_*=f$ 且 $\langle Au-Av,u-v\rangle\ge m\|u-v\|^2$ 对所有 $u,v$ 成立，其中 $m>0$。若 $z$ 满足 $\langle f-Av,z-v\rangle\ge-\epsilon$ 对所有 $v$ 成立，证明 $\|z-u_*\|\le 2\sqrt{\epsilon/m}$。

</div>

<div data-mb-exercise="ch18-ex06">

**习题 18.6。** 设 $X$ 为任意实反身 Banach 空间，$A:X\to X^*$ 半连续于直线且在有界集上有界。若对某个 $m>0$ 及所有 $u,v$ 有 $\langle Au-Av,u-v\rangle\ge m\|u-v\|^2$，证明 $A$ 双射并给逆映射一个全局 Lipschitz 常数。证明强制性时允许 $A(0)\ne0$。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
