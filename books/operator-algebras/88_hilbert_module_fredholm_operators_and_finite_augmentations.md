# 第八十八章　模 Fredholm 算子怎样用有限列修复满射性

Hilbert 空间中的 Fredholm 算子可以通过有限维障碍解释其不满射性，但 Hilbert 模中闭子模不一定有正交补，甚至模紧扰动之后的值域也可能不再闭。为了在代数值内积的环境中定义可加的指数，我们先把 Fredholm 性规定为模紧理想之外的可逆性，再用有限个额外模坐标把算子改造成满射。关键是证明增广算子的核由一个模紧正交投影切出，所以它具有真正的有限生成投射结构。

## 88.1　模紧扰动之外的可逆性

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$H=H_\mathcal A$ 为标准无限列模。记 $\mathcal L=\mathcal L(H)$、$\mathcal K=\mathcal K(H)$，商映射 $q:\mathcal L\to\mathcal L/\mathcal K$。由[第七十章](70_standard_infinite_hilbert_modules_and_compact_matrices.md)，恒等不模紧，故商为非零含幺代数。

称 $T\in\mathcal L$ 为模 Fredholm 算子，若 $q(T)$ 在商代数中可逆。于是这一条件等价于存在 $R\in\mathcal L$，满足
$$
RT-1_H\in\mathcal K,\qquad TR-1_H\in\mathcal K.
$$
事实上商中逆元若存在，任取其原像 $R$ 就满足两个等式；反过来这些等式给 $q(R)$ 作为两侧逆元。因而模紧扰动不改变 Fredholm 性；两个 Fredholm 算子的乘积仍 Fredholm，取伴随也保持 Fredholm 性。

这里不能未经证明地把 Fredholm 性等同于“核与余核都是有限维并且值域闭”。我们将在标准无限列模上建立更适合模结构的有限增广判据。

## 88.2　可伴随满射的正平方

先给一个不同模之间的基本引理；它与定理 74.1 的满射生成行论证相同，但不需要有限源模。

**引理 88.1（满射的正平方可逆）。** 若 $R:X\to Y$ 是两个 Hilbert $\mathcal A$ 模之间的可伴随满射，$Y\ne0$，则 $RR^*$ 在 $\mathcal L(Y)$ 中正可逆；反过来若 $RR^*$ 可逆，则 $R$ 满射，并有可伴随右逆 $R^*(RR^*)^{-1}$。

**证明。** 满射的 Banach 开映射定理给 $C>0$，使每个 $y\in Y$ 有原像 $x\in X$，满足 $\|x\|\le C\|y\|$。给 $h=RR^*$ 和 $W_\varepsilon=\varepsilon(h+\varepsilon1_Y)^{-1}$，由不同模之间的算子 $C^*$ 恒等式，
$$
\|W_\varepsilon R\|^2
=\|W_\varepsilon hW_\varepsilon\|
\le\sup_{t\ge0}\frac{\varepsilon^2t}{(t+\varepsilon)^2}
=\varepsilon/4.
$$
所以 $\|W_\varepsilon y\|\le C\sqrt{\varepsilon}\|y\|/2$。若 $0\in\sigma(h)$，连续函数演算给 $\|W_\varepsilon\|=1$，当 $\varepsilon$ 足够小时矛盾。故 $h$ 正可逆。反向直接由 $R\bigl(R^*(RR^*)^{-1}\bigr)=1_Y$ 成立。

在这种情况下 $\ker R$ 有可伴随正交投影
$$
e=1_X-R^*(RR^*)^{-1}R.
$$
由直接相乘，$e=e^*=e^2$、$Re=0$，且若 $Rx=0$ 则 $ex=x$。故其像恰为核。一般非满射就不能无条件套用这个逆元公式。

## 88.3　挪入有限个坐标使 Fredholm 算子满射

令 $P_N$ 为前 $N$ 个标准坐标的正交投影，$N\ge1$，$i_N:\mathcal A^N\to H$ 为包含映射，伴随为取前 $N$ 个坐标，所以 $i_Ni_N^*=P_N$。

**定理 88.2（有限增广）。** 若 $T\in\mathcal L(H)$ 为模 Fredholm，则存在 $N\ge1,c>0$，使增广行算子
$$
R:H\oplus\mathcal A^N\to H,\qquad R(x,a)=Tx+c i_Na
$$
满射，且其核投影 $e=1-R^*(RR^*)^{-1}R$ 属于 $\mathcal K(H\oplus\mathcal A^N)$。

**证明。** 由于 $q(T)$ 可逆，$q(TT^*)$ 是正可逆元，存在 $\delta>0$ 使 $q(TT^*)\ge\delta1$。利用连续函数 $f(t)=\max(\delta-t,0)$（定义在正实轴），令 $k=f(TT^*)$。由商与连续函数演算相容，
$$
q(k)=f(q(TT^*))=0,\qquad TT^*+k\ge\delta1_H .
$$
故 $k$ 是正模紧算子。第七十章给出 $\|k-P_NkP_N\|\to0$，取 $N$ 使误差小于 $\delta/2$，于是
$$
TT^*+P_NkP_N\ge(\delta/2)1_H.
$$
又 $0\le P_NkP_N\le\|k\|P_N$，选 $c>0$ 使 $c^2\ge\|k\|$，可知
$$
RR^*=TT^*+c^2P_N\ge(\delta/2)1_H.
$$
所以 $R$ 满射。

记 $h=RR^*$。核投影的 $H$ 到 $H$ 块为 $1_H-T^*h^{-1}T$。由于 $h-TT^*\in\mathcal K$，它的商像为
$$
1-q(T)^*(q(T)q(T)^*)^{-1}q(T)=0.
$$
故这个块模紧。其余三个块都有至少一侧为有限列模 $\mathcal A^N$，因此作为相应模间算子是有限秩一和：例如对从 $\mathcal A^N$ 到 $H$ 的可伴随算子 $B$，$Bx=\sum_i(Be_i)\langle e_i,x\rangle$；反方向取伴随即可。右下块同理由标准基展开。这些秩一算子嵌入直和的相应块中仍是秩一算子，所以整个核投影属于 $\mathcal K(H\oplus\mathcal A^N)$。

若 $R=(T,B):H\oplus\mathcal A^m\to H$ 为任意可伴随满射（$m\ge0$，允许空有限模），同样的证明表明其核投影模紧，因为 $BB^*$ 是模紧且 $q(RR^*)=q(TT^*)$。若 $m=0$ 则没有其余有限块。此结论将在下一章证明不同增广选择给出同一个指数时使用。

## 88.4　紧投影的像确实是有限投射模

**命题 88.3（Fredholm 增广的有限核结构）。** 若 $e$ 为任一 Hilbert 模 $X$ 上的模紧投影，则 $eX$ 代数有限生成，并且与某个 $p\mathcal A^n$ 酉同构。特别地，定理 88.2 中的 $\ker R$ 具有这种结构。

**证明。** $eX$ 是闭子模，因为它是有界投影的像。由于 $e$ 是秩一算子的范数极限，将其左右乘 $e$ 并限制到 $eX$，得到恒等算子作为 $\theta_{ex,ey}$ 的有限和之范数极限（各向量位于 $eX$）。于是 $1_{eX}\in\mathcal K(eX)$，由命题 74.2 得 $eX$ 代数有限生成，再由定理 74.1 得投影表示。若 $e=0$，就是零模并可取 $p=0$。

这一步既没有假设 $\ker T$ 有补，也没有在原始 $T$ 上要求值域闭；有限结构属于经增广后得到的核。

## 习题

[查看本章题解](SOLUTIONS.md#第八十八章)

<div data-mb-exercise="ch88-ex01">

**练习 88.1（单边移位模 Fredholm）。** 令 $S$ 为 $H_\mathcal A$ 的单边右移。证明 $S$ 和 $S^*$ 均模 Fredholm，写出各自的商逆及模紧缺陷。

</div>

<div data-mb-exercise="ch88-ex02">

**练习 88.2（Fredholm 值域可能不闭）。** 取 $\mathcal A=C([0,1])$，令 $T$ 为对角算子，首坐标左乘函数 $a(t)=t$，其余坐标不变。证明 $T$ 模 Fredholm、核为零，但值域不闭。

</div>

<div data-mb-exercise="ch88-ex03">

**练习 88.3（对角凸起的修复）。** 沿用练习 88.2，对 $R(x,b)=Tx+i_1b$ 求 $RR^*$ 的对角表达式，证明它可逆，并直接识别 $\ker R$。

</div>

<div data-mb-exercise="ch88-ex04">

**练习 88.4（右逆的选择）。** 若 $R:X\to Y$ 满射可伴随且 $Y\ne0$，令 $Q=R^*(RR^*)^{-1}$。证明 $QR$ 和 $1_X-QR$ 为互补正交投影，求 $QY$ 与 $\ker R$ 的关系。

</div>

<div data-mb-exercise="ch88-ex05">

**练习 88.5（可逆模紧算子是否存在）。** 在标准无限列模 $H_\mathcal A$ 中，证明没有可逆的模紧算子。说明若某次增广中的核投影为恒等投影，且源模含一个标准无限列直和分量，这将导致什么矛盾。

</div>
