# 第八十二章　Hilbert 空间的 inf–sup 条件与混合方程

对于不满足全空间强制性条件的变分方程，可通过未知空间与测试空间之间的 inf–sup 条件研究适定性。本章先建立有界双（半双）线性形式对应方程的单射、满射及稳定性判据，再研究混合约束方程在约束算子下界与核上强制性条件下的存在唯一性和范数估计。

## 82.1 变分方程的 inf–sup 条件及适定性

设 $X,Y$ 是同一标量域 $\mathbb F$（实数或复数）上的 Hilbert 空间，内积对第一变量线性。令 $b:X\times Y\to\mathbb F$ 有界，对 $x$ 线性，对 $y$ 共轭线性，且给定有界共轭线性泛函 $\ell:Y\to\mathbb F$，在实情形共轭线性就是线性。按[第六章的 Riesz 表示](06_riesz_representation_for_hilbert_spaces.md)，对 $y\mapsto\overline{b(x,y)}$ 与 $y\mapsto\overline{\ell(y)}$ 分别取表示向量 $Lx,f\in Y$，再取共轭，得到 $b(x,y)=\langle Lx,y\rangle$ 和 $\ell(y)=\langle f,y\rangle$。由表示的唯一性与范数等式，$L:X\to Y$ 有界线性。求 $b(x,y)=\ell(y)$ 对所有 $y\in Y$ 成立，等价于 $Lx=f$。

假设

$$
\sup_{\|y\|\le1}|b(x,y)|\ge\beta\|x\|\quad(x\in X,\ \beta>0),
\qquad
b(x,y)=0\ \text{对所有 }x\ \Longrightarrow y=0.
$$

闭单位球上的上确界恰为 $\|Lx\|$，故第一条等价于 $\|Lx\|\ge\beta\|x\|$，蕴涵单射、闭值域及值域上的有界逆估计。当 $X,Y$ 均非零，亦可写为 $\inf_{\|x\|=1}\sup_{\|y\|=1}|b(x,y)|\ge\beta$。采用闭单位球的原表述可涵盖零空间。第二条等价于 $\ker L^*=\{0\}$，由[第八十一章的值域正交关系](81_hilbert_closed_range_and_moore_penrose_inverse.md)知值域稠密。合并两条得 $L$ 双射，且解满足 $\|x\|\le\beta^{-1}\|f\|=\beta^{-1}\|\ell\|$。反之，若对于每个连续共轭线性右端均存在唯一解，则 $L$ 是有界双射，由有界逆定理得某个 $\beta>0$ 的统一下界；满射也给伴随零核。零空间同时为零时取任意 $\beta>0$ 即可。右移满足第一条却不满足第二条；以 $1/n$ 为对角元的对角算子满足第二条但不具有统一正下界。

## 82.2 混合方程的核上强制性条件

设 $A:X\to X$、$B:X\to Y$ 有界线性，给定 $f\in X$ 与 $g\in Y$，求混合方程的解 $(x,\lambda)\in X\times Y$。

$$
Ax+B^*\lambda=f,\qquad Bx=g.
$$

令 $Z=\ker B$。假设存在 $\alpha,\beta>0$，使 $\|B^*y\|\ge\beta\|y\|$ 对所有 $y\in Y$ 成立，且 $\operatorname{Re}\langle Az,z\rangle\ge\alpha\|z\|^2$ 对所有 $z\in Z$ 成立。第一条下界给出 $\ker B^*=\{0\}$ 并保证 $\operatorname{ran}B^*$ 闭；由闭值域定理知 $\operatorname{ran}B$ 闭，再由其正交补为 $\ker B^*=\{0\}$ 知 $B$ 满射。若 $Y\ne\{0\}$，则 $B^*\ne0$ 且约化最小模 $\gamma(B^*)\ge\beta$，又 $\gamma(B)=\gamma(B^*)$，故 $\|B^\dagger\|\le\beta^{-1}$。因此取 $x_g=B^\dagger g$ 可得 $Bx_g=g$ 及 $\|x_g\|\le\beta^{-1}\|g\|$。若 $Y=\{0\}$，取 $x_g=0$，相同结论仍成立。

写 $x=x_g+z$，$z\in Z$。$Z$ 是闭子空间，记 $P_Z:X\to Z$ 为正交投影。将第一式正交投影到 $Z$ 上，乘子项的正交投影为零，因为 $\operatorname{ran}B^*=Z^\perp$。从而先求解

$$
Cz=P_Z(f-Ax_g),\qquad C=P_ZA|_Z .
$$

对 $z\in Z$ 有 $\langle Cz,z\rangle=\langle Az,z\rangle$，故 $C$ 具有相同的强制性常数 $\alpha$，且 $\|C\|\le\|A\|$。对型 $(z,w)\mapsto\langle Cz,w\rangle$ 及右端 $w\mapsto\langle P_Z(f-Ax_g),w\rangle$（$z,w\in Z$）应用[第六章定理 6.7（Lax–Milgram）](06_riesz_representation_for_hilbert_spaces.md)，得 $Z$ 中唯一的 $z$，且 $\|z\|\le\alpha^{-1}(\|f\|+\|A\|\|x_g\|)$。若 $Z=\{0\}$，直接取 $z=0$。置 $x=x_g+z$，则 $Bx=g$，并由压缩方程得 $P_Z(f-Ax)=0$，因而 $f-Ax\in Z^\perp=\operatorname{ran}B^*$。由 $B^*$ 单射得唯一的 $\lambda$ 满足 $B^*\lambda=f-Ax$，故原混合方程成立。反向，任一混合方程解均满足 $x-x_g\in Z$ 及上述压缩方程，故其 $x$ 必与所构造者相同，继而由 $B^*$ 单射知 $\lambda$ 也唯一。

## 82.3 混合方程的稳定性估计

由上述构造及范数估计可得

$$
\begin{aligned}
\|x\|&\le\alpha^{-1}\|f\|
  + \beta^{-1}(1+\|A\|/\alpha)\|g\|,\\
\|\lambda\|&\le\beta^{-1}(\|f\|+\|A\|\|x\|).
\end{aligned}
$$

若 $\beta$ 趋于零，约束右逆及乘子的恢复估计均可能失去统一界；若 $\alpha$ 趋于零，则核方向的求解估计可能失去统一界。上述结论无需 $A$ 在全部 $X$ 上可逆，亦无需借助 $A^{-1}$ 消元。$A$ 若额外在整个 $X$ 上强制，则还可通过消元得到 Schur 补方程，见最后一题。

## 82.4 习题

<div data-mb-exercise="ch82-ex01">

**1. 右移与左移的 inf–sup 条件。** 在 $\ell^2$ 上分别验证右移和左移是否满足 82.1 的两个条件。指出未满足的适定性条件。

</div>

<div data-mb-exercise="ch82-ex02">

**2. 非对称矩阵的适定性与最佳常数。** 在 $\mathbb R^2$ 上令 $L(x_1,x_2)=(x_1-qx_2,qx_1+x_2)$，$q\in\mathbb R$。求最佳 $\beta$，并说明该非对称情形仍具有存在唯一性。

</div>

<div data-mb-exercise="ch82-ex03">

**3. 核上强制性条件下的混合方程。** 令 $X=\mathbb R^2$、$Y=\mathbb R$、$B(x)=x_1$，且 $A=\operatorname{diag}(0,a)$、$a>0$。求对任意 $(f_1,f_2,g)$ 的解，并给出相应的 $\alpha$ 和 $\beta$。

</div>

<div data-mb-exercise="ch82-ex04">

**4. 约束稠密值域不足的反例。** 在 $X=Y=\ell^2$ 取 $A=I$、$Be_n=e_n/n$。证明约束算子的伴随为单射而不具有统一正下界，再给一个 $g$ 使整个混合方程无解。

</div>

<div data-mb-exercise="ch82-ex05">

**5. 全空间强制性下的 Schur 补。** 设 $X\ne\{0\}$，且仍满足前述约束下界。另假设 $A$ 在整个 $X$ 上满足同一个强制性估计。通过消元 $x$ 得到乘子方程，并证明 $BA^{-1}B^*$ 的强制性常数至少为 $\alpha\beta^2/\|A\|^2$。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
