# 第八十二章　Hilbert 空间的 inf–sup 条件与混合约束

对于不满足全空间强制性条件的变分方程，可通过未知空间与测试空间之间的 inf–sup 条件研究适定性。本章先建立有界双（半双）线性形式对应方程的单射、满射及稳定性判据，再研究混合约束方程在约束算子下界与核上强制性条件下的存在唯一性和范数估计。

## 82.1 两类失败有不同的检验

设 $X,Y$ 是同一标量域 $\mathbb F$（实数或复数）上的 Hilbert 空间，内积对第一变量线性。令 $b:X\times Y\to\mathbb F$ 有界，对 $x$ 线性，对 $y$ 共轭线性，且给定有界共轭线性泛函 $\ell:Y\to\mathbb F$，在实情形共轭线性就是线性。按[第六章的 Riesz 表示](06_riesz_representation_for_hilbert_spaces.md)，对 $y\mapsto\overline{b(x,y)}$ 与 $y\mapsto\overline{\ell(y)}$ 分别取表示向量 $Lx,f\in Y$，再取共轭，得到 $b(x,y)=\langle Lx,y\rangle$ 和 $\ell(y)=\langle f,y\rangle$。由表示的唯一性与范数等式，$L:X\to Y$ 有界线性。求 $b(x,y)=\ell(y)$ 对所有 $y\in Y$ 成立，等价于 $Lx=f$。

假设

$$
\sup_{\|y\|\le1}|b(x,y)|\ge\beta\|x\|\quad(x\in X,\ \beta>0),
\qquad
b(x,y)=0\ \text{对所有 }x\ \Longrightarrow y=0.
$$

第一条等价于 $\|Lx\|\ge\beta\|x\|$，由此知算子单射、值域闭，且其逆在值域上有界。对非零 $X,Y$，归一化到单位球面后可写为 $\inf_{\|x\|=1}\sup_{\|y\|=1}|b(x,y)|\ge\beta$，这就是 inf–sup 条件。采用闭单位球的表述亦涵盖零空间。第二条等价于 $\ker L^*=\{0\}$，由[第八十一章的值域正交关系](81_hilbert_closed_range_and_moore_penrose_inverse.md)知值域稠密。结合两条件知算子为双射，以及 $\|x\|\le\beta^{-1}\|f\|$。右移算子说明第一条不推出第二条：其具有统一下界而其像的正交补非零。相反，以 $1/n$ 为对角元的对角算子具有稠密值域却无严格正的统一下界。

## 82.2 只在约束核里要求强制性

设 $A:X\to X$、$B:X\to Y$ 有界线性，给定 $f\in X$ 与 $g\in Y$，求混合方程的解 $(x,\lambda)\in X\times Y$。

$$
Ax+B^*\lambda=f,\qquad Bx=g.
$$

令 $Z=\ker B$。假设约束满足 $\|B^* y\|\ge\beta\|y\|$ 对所有 $y\in Y$ 成立，并且 $A$ 在 $Z$ 上满足 $\operatorname{Re}\langle Az,z\rangle\ge\alpha\|z\|^2$ 对所有 $z\in Z$ 成立，其中 $\alpha,\beta>0$。第一条下界推出 $\ker B^*=\{0\}$ 与 $\operatorname{ran}B^*$ 闭。第八十一章的闭值域定理推出 $B$ 满射。若 $Y\ne\{0\}$，由该章的原算子与伴随算子的约化最小模相等，得 $\|B^\dagger\|\le\beta^{-1}$。因此可取 $x_g=B^\dagger g$，满足 $Bx_g=g$ 和 $\|x_g\|\le\beta^{-1}\|g\|$。若 $Y=\{0\}$，可直接取 $x_g=0$。

写 $x=x_g+z$，$z\in Z$。$Z$ 是闭子空间，记 $P_Z:X\to Z$ 为正交投影。将第一式正交投影到 $Z$ 上，乘子项的正交投影为零，因为 $\operatorname{ran}B^*=Z^\perp$。从而先求解

$$
Cz=P_Z(f-Ax_g),\qquad C=P_ZA|_Z .
$$

对 $z\in Z$ 有 $\langle Cz,z\rangle=\langle Az,z\rangle$，故 $C$ 具有相同的强制性常数，且 $\|C\|\le\|A\|$。对型 $(z,w)\mapsto\langle Cz,w\rangle$ 及右端 $w\mapsto\langle P_Z(f-Ax_g),w\rangle$（$z,w\in Z$）应用[第六章定理 6.7（Lax–Milgram）](06_riesz_representation_for_hilbert_spaces.md)，得到 $Z$ 中唯一的 $z$。正交投影的范数至多为一，所以 $\|z\|\le\alpha^{-1}(\|f\|+\|A\|\|x_g\|)$。若 $Z=\{0\}$，取 $z=0$。另一方面 $P_Z(f-Ax)=0$，故 $f-Ax\in Z^\perp=\operatorname{ran}B^*$。由于 $B^*$ 单射，存在唯一 $\lambda$ 使 $B^*\lambda=f-Ax$。

## 82.3 两个常数控制两种不稳定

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

**1. 测试右移和左移。** 在 $\ell^2$ 上分别验证右移和左移是否满足 82.1 的两个条件。指出未满足的适定性条件。

</div>

<div data-mb-exercise="ch82-ex02">

**2. 不对称但有稳定估计。** 在 $\mathbb R^2$ 上令 $L(x_1,x_2)=(x_1-qx_2,qx_1+x_2)$，$q\in\mathbb R$。求最佳 $\beta$，并说明该非对称情形仍具有存在唯一性。

</div>

<div data-mb-exercise="ch82-ex03">

**3. 全空间没有强制性也能解。** 令 $X=\mathbb R^2$、$Y=\mathbb R$、$B(x)=x_1$，且 $A=\operatorname{diag}(0,a)$、$a>0$。求对任意 $(f_1,f_2,g)$ 的解，并给出相应的 $\alpha$ 和 $\beta$。

</div>

<div data-mb-exercise="ch82-ex04">

**4. 不能用稠密值域替代约束下界。** 在 $X=Y=\ell^2$ 取 $A=I$、$Be_n=e_n/n$。证明约束算子的伴随为单射而不具有统一正下界，再给一个 $g$ 使整个混合方程无解。

</div>

<div data-mb-exercise="ch82-ex05">

**5. 什么时候可以形成 Schur 补？** 设 $X\ne\{0\}$，且仍满足前述约束下界。另假设 $A$ 在整个 $X$ 上满足同一个强制性估计。通过消元 $x$ 得到乘子方程，并证明 $BA^{-1}B^*$ 的强制性常数至少为 $\alpha\beta^2/\|A\|^2$。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
