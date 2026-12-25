# 第八十二章　Hilbert 空间的 inf–sup 条件与混合约束

某些方程没有对称的能量形式，某些方程只在满足约束的方向上有能量下界。若仍用“在整个空间上强制正性”来检查，就会错过很多本来稳定可解的问题。换一个角度：先问每个未知向量是否能被某个测试向量稳定探测，再问是否还有一类测试方向完全观察不到。加上约束以后，第一条能量估计只需留在约束的核里；剩下的方向则由约束本身的下界处理。

## 82.1 两类失败有不同的检验

设 $X,Y$ 是同一标量域 $\mathbb F$（实数或复数）上的 Hilbert 空间，内积对第一变量线性。令 $b:X\times Y\to\mathbb F$ 有界，对 $x$ 线性，对 $y$ 共轭线性，且给定有界共轭线性泛函 $\ell:Y\to\mathbb F$，在实情形共轭线性就是线性。按[第六章的 Riesz 表示](06_riesz_representation_for_hilbert_spaces.md)，对 $y\mapsto\overline{b(x,y)}$ 与 $y\mapsto\overline{\ell(y)}$ 分别取表示向量 $Lx,f\in Y$，再取共轭，得到 $b(x,y)=\langle Lx,y\rangle$ 和 $\ell(y)=\langle f,y\rangle$。由表示的唯一性与范数等式，$L:X\to Y$ 有界线性。求 $b(x,y)=\ell(y)$ 对所有 $y\in Y$ 成立，等价于 $Lx=f$。

假设

$$
\sup_{\|y\|\le1}|b(x,y)|\ge\beta\|x\|\quad(x\in X,\ \beta>0),
\qquad
b(x,y)=0\ \text{对所有 }x\ \Longrightarrow y=0.
$$

第一条就是 $\|Lx\|\ge\beta\|x\|$，保证单射、值域闭与逆估计。对非零 $X,Y$，归一化到单位球面后可写为 $\inf_{\|x\|=1}\sup_{\|y\|=1}|b(x,y)|\ge\beta$，这就是 inf–sup 条件。按闭单位球写时，零空间上也有定义。第二条就是 $\ker L^*=\{0\}$，由[第八十一章的值域正交关系](81_hilbert_closed_range_and_moore_penrose_inverse.md)知值域稠密。两条合起来给双射，以及 $\|x\|\le\beta^{-1}\|f\|$。右移算子说明第一条不推出第二条：每个输入都可以稳定测到，却有一条测试方向没有任何输入投影过去。相反，一个像 $1/n$ 那样逐渐缩小的对角算子可以没有消失的测试方向，但第一条仍然失败。

## 82.2 只在约束核里要求强制性

设 $A:X\to X$、$B:X\to Y$ 有界线性，给定 $f\in X$ 与 $g\in Y$，求混合方程的解 $(x,\lambda)\in X\times Y$。

$$
Ax+B^*\lambda=f,\qquad Bx=g.
$$

令 $Z=\ker B$。假设约束满足 $\|B^* y\|\ge\beta\|y\|$ 对所有 $y\in Y$ 成立，并且 $A$ 在 $Z$ 上满足 $\operatorname{Re}\langle Az,z\rangle\ge\alpha\|z\|^2$ 对所有 $z\in Z$ 成立，其中 $\alpha,\beta>0$。第一条下界给 $\ker B^*=\{0\}$ 与 $\operatorname{ran}B^*$ 闭。第八十一章的闭值域定理便给 $B$ 满射。若 $Y\ne\{0\}$，由该章的正向与伴随缩减下界相等，得 $\|B^\dagger\|\le\beta^{-1}$。因此可取 $x_g=B^\dagger g$，满足 $Bx_g=g$ 和 $\|x_g\|\le\beta^{-1}\|g\|$。若 $Y=\{0\}$，可直接取 $x_g=0$。

写 $x=x_g+z$，$z\in Z$。$Z$ 是闭子空间，记 $P_Z:X\to Z$ 为正交投影。把第一式投影到 $Z$ 上，乘子项消失，因为 $\operatorname{ran}B^*=Z^\perp$。于是先求

$$
Cz=P_Z(f-Ax_g),\qquad C=P_ZA|_Z .
$$

对 $z\in Z$ 有 $\langle Cz,z\rangle=\langle Az,z\rangle$，故 $C$ 保持给定的强制性，且 $\|C\|\le\|A\|$。对型 $(z,w)\mapsto\langle Cz,w\rangle$ 及右端 $w\mapsto\langle P_Z(f-Ax_g),w\rangle$（$z,w\in Z$）应用[第六章定理 6.7（Lax–Milgram）](06_riesz_representation_for_hilbert_spaces.md)，得到 $Z$ 中唯一的 $z$。正交投影的范数至多为一，所以 $\|z\|\le\alpha^{-1}(\|f\|+\|A\|\|x_g\|)$。若 $Z=\{0\}$，就是 $z=0$。最后 $P_Z(f-Ax)=0$，故 $f-Ax\in Z^\perp=\operatorname{ran}B^*$。由于 $B^*$ 单射，存在唯一 $\lambda$ 使 $B^*\lambda=f-Ax$。

## 82.3 两个常数控制两种不稳定

从构造可以直接读出

$$
\begin{aligned}
\|x\|&\le\alpha^{-1}\|f\|
  + \beta^{-1}(1+\|A\|/\alpha)\|g\|,\\
\|\lambda\|&\le\beta^{-1}(\|f\|+\|A\|\|x\|).
\end{aligned}
$$

若 $\beta$ 很小，约束提举和乘子恢复都可能不稳定；若 $\alpha$ 很小，则即使已经找到满足约束的向量，也很难稳定地决定核方向的修正。这里没有要求 $A$ 在全部 $X$ 上可逆，更没有用假设不存在的 $A^{-1}$ 来形成消元公式。$A$ 若额外在整个 $X$ 上强制，才可在另一种思路下得到 Schur 补，见最后一题。

## 82.4 习题

<div data-mb-exercise="ch82-ex01">

**1. 测试右移和左移。** 在 $\ell^2$ 上分别检查右移和左移是否满足 82.1 的两个条件。说明它们各自仍缺少哪一种结论。

</div>

<div data-mb-exercise="ch82-ex02">

**2. 不对称但有稳定估计。** 在 $\mathbb R^2$ 上令 $L(x_1,x_2)=(x_1-qx_2,qx_1+x_2)$，$q\in\mathbb R$。算出最佳的 $\beta$，并说明为何矩阵不对称也不妨碍求解。

</div>

<div data-mb-exercise="ch82-ex03">

**3. 全空间没有强制性也能解。** 令 $X=\mathbb R^2$、$Y=\mathbb R$、$B(x)=x_1$，且 $A=\operatorname{diag}(0,a)$、$a>0$。求对任意 $(f_1,f_2,g)$ 的解，给出正文所用的 $\alpha$ 和 $\beta$。

</div>

<div data-mb-exercise="ch82-ex04">

**4. 不能用稠密值域替代约束下界。** 在 $X=Y=\ell^2$ 取 $A=I$、$Be_n=e_n/n$。说明约束算子的伴随无核而约束下界失败，再给一个 $g$ 使整个混合方程无解。

</div>

<div data-mb-exercise="ch82-ex05">

**5. 什么时候可以形成 Schur 补？** 设 $X\ne\{0\}$，且正文的约束下界仍成立。另假设 $A$ 在整个 $X$ 上满足同一个强制性估计。通过消去 $x$ 得到乘子方程，并证明 $BA^{-1}B^*$ 的强制性常数至少为 $\alpha\beta^2/\|A\|^2$。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
