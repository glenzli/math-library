# 第一百一十五章　Green 平衡测度的混合性与精确性

上一章得到转移算子在 Julia 集上的逐点极限。现在利用不变概率将该点态收敛升级到平方可积函数的范数收敛。这条升级导出动力系统在平衡测度下的混合性，还给出更强的精确性：随着迭代不断遗失可能区分先前轨迹的信息，越来越远的未来事件最终只能保留概率零或一的内容。本章以 Hilbert 空间投影证明这一结论。

## 115.1 Koopman 算子与转移算子的伴随

在概率空间 $(J_p,\mu_p)$ 中记 $\mathcal H=L^2(J_p,\mu_p;\mathbb C)$，内积以第一变量线性。定义 Koopman 算子

$$
Uf=f\circ p.
$$

由于 $p_\#\mu_p=\mu_p$，它保持 $L^2$ 范数，故为有界等距算子；但一般不满射，因为不同前像上的函数值未必相同。

对连续 $f$，前一章的转移算子 $\mathcal L$ 为各前像的计重平均，由 Cauchy–Schwarz（权重为概率），

$$
|\mathcal L f(z)|^2\le\mathcal L(|f|^2)(z).
$$

用平衡性积分，得到 $\|\mathcal L f\|_2\le\|f\|_2$。连续函数在紧度量空间上的有限正则 Borel 测度的 $L^2$ 中稠密（可用正则性逼近指标函数），因此 $\mathcal L$ 唯一延拓为 $\mathcal H$ 上的压缩算子，仍记为 $\mathcal L$。此延拓按 $L^2$ 等价类定义，不必对任意代表函数的每个前像分别赋予有意义的值。

对连续 $f,g$，由平衡性及乘法拉出恒等式，

$$
\langle Uf,g\rangle=\int(f\circ p)\overline g\,d\mu_p
=\int\mathcal L((f\circ p)\overline g)d\mu_p
=\int f\,\overline{\mathcal Lg}\,d\mu_p
=\langle f,\mathcal Lg\rangle.
$$

由连续稠密性和算子有界性，此式对所有 $L^2$ 函数有效，所以 $\mathcal L=U^*$。又 $\mathcal L U=I$ 对连续函数成立，延拓后同样成立（也可由 $U$ 为等距算子直接得到）。

## 115.2 转移算子的强收敛及混合性

对连续 $f$，第114章知 $\mathcal L^n f(z)\to\int f\,d\mu_p$ 对全部 $z\in J_p$ 成立，且均由 $\|f\|_\infty$ 控制；由支配收敛，

$$
\|\mathcal L^n f-\textstyle\int f\,d\mu_p\|_2\longrightarrow0.
$$

对于一般 $f\in L^2$，选连续 $h$ 使 $\|f-h\|_2\le\epsilon$。由 $\mathcal L^n$ 压缩、$\mu_p$ 为概率（从而 $|\int(f-h)d\mu_p|\le\|f-h\|_2$），

$$
\|\mathcal L^n f-\textstyle\int f\,d\mu_p\|_2
\le2\epsilon+\|\mathcal L^n h-\textstyle\int h\,d\mu_p\|_2.
$$

先令 $n\to\infty$，再令 $\epsilon\to0$，得到

$$
\boxed{\mathcal L^n f\longrightarrow \textstyle\int f\,d\mu_p\quad\text{于 }L^2\qquad(f\in L^2).}
$$

利用伴随关系，对任意 $f,g\in L^2$，

$$
\begin{aligned}
\langle f,U^ng\rangle&=\langle \mathcal L^nf,g\rangle\\
&\longrightarrow\left(\int f\,d\mu_p\right)\overline{\left(\int g\,d\mu_p\right)}.
\end{aligned}
$$

这里使用内积对第一变量线性的约定，第二个积分出现复共轭。展开即

$$
\int f(z)\overline{g(p^{\circ n}(z))}\,d\mu_p(z)\to
\left(\int f\,d\mu_p\right)\overline{\left(\int g\,d\mu_p\right)}.
$$

这就是混合性（至少二阶混合）。特别取集合指示函数得到

$$
\mu_p(A\cap p^{-n}(B))\to\mu_p(A)\mu_p(B).
$$

混合性蕴含遍历性：若 $p^{-1}(A)=A$ 模零集成立，则左侧取 $B=A$ 时恒为 $\mu_p(A)$，极限又必须是 $\mu_p(A)^2$，故其概率只有零、一两种。

## 115.3 未来信息与 Hilbert 正交投影

令 $\mathcal B$ 为 Julia 集 Borel $\sigma$ 代数并补入所有 $\mu_p$ 零集。令 $\mathcal B_n$ 为由 $p^{\circ n}$ 的 Borel 像信息生成、再补入零集的 $\sigma$ 代数，即由所有 $p^{-n}(B)$ 的 Borel 原像生成并完成。于是 $\mathcal B_{n+1}\subset\mathcal B_n$，因为第 $n+1$ 次迭代由第 $n$ 次迭代再作一次 $p$ 决定。这里一份 $\mathcal B_n$ 可测函数只 “观察” 第 $n$ 次迭代点，不直接观察初始点。

令 $\mathcal H_n=U^n\mathcal H$；因 $U$ 等距，$\mathcal H_n$ 闭。实际上

$$
\mathcal H_n=L^2(J_p,\mathcal B_n,\mu_p).
$$

一方面 $U^nf=f\circ p^{\circ n}$ 是 $\mathcal B_n$ 可测（对等价类选择 Borel 代表即可），而另一方面所有生成事件 $p^{-n}(B)$ 的指标函数均为 $U^n\mathbf1_B$，这类事件的有限线性组合在 $\mathcal B_n$ 的 $L^2$ 中稠密（原像族自己是 $\sigma$ 代数，加入零集不影响 $L^2$ 类）。因 $\mathcal H_n$ 闭，得等号。

定义 $Q_n=U^n\mathcal L^n$。由 $\mathcal L=U^*$、$\mathcal L^nU^n=I$，可核查 $Q_n^*=Q_n$ 且 $Q_n^2=Q_n$。其像恰为 $\mathcal H_n$，因为 $Q_n$ 的输出位于其中，而对 $U^nf$ 的作用为 $U^nf$。所以 $Q_n$ 是到该闭子空间的正交投影，即 $L^2$ 条件期望 $\mathbb E(f\mid\mathcal B_n)$。这一解释也可由它与所有 $\mathcal B_n$ 可测平方可积测试函数具有相同配对来核对。

## 115.4 尾部平凡与精确性

由 115.2 的强收敛和 $U^n$ 的等距性，它保持常数，因此

$$
\|Q_n f-\textstyle\int f\,d\mu_p\|_2
=\|\mathcal L^nf-\textstyle\int f\,d\mu_p\|_2\to0.
$$

设 $A$ 属于尾部 $\sigma$ 代数 $\mathcal T=\bigcap_{n\ge0}\mathcal B_n$。取 $f=\mathbf1_A$，由于它属于所有 $\mathcal H_n$，$Q_n f=f$ 对每个 $n$ 成立。但由上述极限，$f=\int f\,d\mu_p$ 于 $L^2$，即该指示函数几乎处处等于其概率这个常数。因而 $\mu_p(A)\in\{0,1\}$。

这种尾部 $\sigma$ 代数在概率意义下平凡的性质，称为保测变换的精确性（exactness）。因此 $p$ 在其 Green 平衡测度下不仅遍历、混合，而且精确。这里的尾信息是远期迭代点本身生成的事件，并非一般的初始点原像集合之间任意的交；上述投影证明确保了该解释。

进一步有一个一般事实：递减的闭子空间 $\mathcal H_n$ 的正交投影 $Q_n$ 强收敛到交集上的正交投影。因为 $m\ge n$ 时 $Q_mQ_n=Q_nQ_m=Q_m$，所以

$$
\|Q_n f-Q_m f\|^2=\|Q_n f\|^2-\|Q_m f\|^2.
$$

右侧因投影范数单调非增且非负而趋零，得到某强极限 $q$；每个固定 $\mathcal H_n$ 都闭，故 $q$ 在交内，且 $f-q$ 与交内每个向量正交，故 $q$ 为所需投影。在当前情形，我们已经直接认出其极限为常数子空间的投影。该事实还说明信息丢失的限制与 $L^2$ 子空间投影的限制完全一致。

本章证明的是定性的混合或精确性，未给出交相关衰减的统一速度。尽管幂映射的有限 Fourier 模式可以在有限步后直接消失，任意一般 Julia 集以及任意 $L^2$ 函数的收敛速度仍需要额外条件。

## 115.5 习题

<div data-mb-exercise="ch115-ex01">

证明在 Green 平衡概率的 $L^2$ 空间中 Koopman 算子是等距算子、转移算子延拓为压缩算子，且互为伴随（$\mathcal L=U^*$）。

</div>

<div data-mb-exercise="ch115-ex02">

由 Brolin 前像极限和连续函数稠密性证明 $\mathcal L^nf$ 在 $L^2$ 中强收敛于常数积分，并推导混合性及遍历性。

</div>

<div data-mb-exercise="ch115-ex03">

证明 $\mathcal H_n=U^nL^2$ 是由第 $n$ 次迭代点生成的 $L^2$ 子空间，$Q_n=U^n\mathcal L^n$ 为其正交投影。

</div>

<div data-mb-exercise="ch115-ex04">

利用投影强收敛至常数证明尾部 $\sigma$ 代数平凡；再独立证明递减闭子空间上的正交投影强收敛到交集投影的一般事实。

</div>

<div data-mb-exercise="ch115-ex05">

在 $p(z)=z^d$ 的单位圆上计算 $U^n,\mathcal L^n,Q_n$ 对频率 $e_k(z)=z^k$ 的作用，直接用 Parseval 对任意 $L^2$ 函数核对转移算子强收敛结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
