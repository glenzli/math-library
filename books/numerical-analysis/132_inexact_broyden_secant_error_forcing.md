# 第一百三十二章 不精确 Broyden：平方可和割线误差、强迫参数与求值精度

实际方程求解中既有线性系统求解残差，也可能有函数求值误差导致的割线污染。上一章的 Frobenius 平方误差账本可以同时处理两种误差。关键是对割线误差施加相对于实际步长的平方可和条件，而对线性求解残差采用相对于当前真实函数值的强迫条件。本章给出可检验的充分局部条件及不能忽略误差尺度的简单反例。

## 132.1 两种不同的扰动模型

仍设 $F(x_*)=0$、$J=F'(x_*)$ 可逆。记 $e_k=x_k-x_*$、$E_k=B_k-J$。考虑迭代

$$
B_k s_k=-F(x_k)+r_k,\qquad x_{k+1}=x_k+s_k ,
$$

其中 $r_k$ 为真实线性系统残差；同时可用于更新的割线向量为

$$
\widetilde y_k=F(x_{k+1})-F(x_k)+w_k .
$$

$w_k$ 是割线污染。仍按上一章更新

$$
B_{k+1}=B_k+\frac{(\widetilde y_k-B_k s_k)s_k^\mathsf T}{\|s_k\|^2}.
$$

假设有非负序列 $\theta_k,\epsilon_k$ 给出

$$
\|r_k\|\le\theta_k\|F(x_k)\|,\qquad
\|w_k\|\le\epsilon_k\|s_k\|.
$$

前一约束称为强迫参数控制，后一约束是相对割线误差控制。若函数值已经是零，算法可以直接停止。若 $F(x_k)\ne0$、$\theta_k<1$ 且 $B_k$ 可逆，则 $s_k\ne0$，因为 $s_k=0$ 会给 $\|r_k\|=\|F(x_k)\|$ 与约束矛盾。故更新分母合法。

## 132.2 含噪割线的平方账本

设 $\eta_k=F(x_{k+1})-F(x_k)-Js_k$。上一章的正交分解无需改变，直接有

$$
E_{k+1}=E_k(I-P_{s_k})+\frac{(\eta_k+w_k)s_k^\mathsf T}{\|s_k\|^2},
$$

从而

$$
\boxed{\|E_{k+1}\|_F^2=
\|E_k\|_F^2-\frac{\|E_ks_k\|^2}{\|s_k\|^2}
+\frac{\|\eta_k+w_k\|^2}{\|s_k\|^2}.}
$$

若 $F'$ 在所处凸邻域内具有 Lipschitz 常数 $L$，且本步已知 $\|e_{k+1}\|\le\|e_k\|$，则

$$
\frac{\|\eta_k+w_k\|}{\|s_k\|}
\le L\|e_k\|+\epsilon_k.
$$

因此在这一条件下，

$$
\|E_{k+1}\|_F^2
\le\|E_k\|_F^2-\frac{\|E_ks_k\|^2}{\|s_k\|^2}
+2L^2\|e_k\|^2+2\epsilon_k^2 .
$$

它表明只要迭代误差平方可和、相对割线污染平方可和，矩阵误差的增加就具有有限预算，同时方向误差平方和也有界。此处不能先假设迭代收敛再循环地用账本证明收敛；下面以归纳方式同时建立线性收敛与矩阵误差预算。

## 132.3 充分条件下的稳健局部线性收敛

设 $F$ 在闭球 $\overline B(x_*,R_0)$ 的邻域可微，且 $F'$ 在球上 $L$-Lipschitz。令 $\beta=\|J^{-1}\|$、$\Gamma=1/(4\beta)$、$M=\|J\|$，所有向量范数及算子范数均为 Euclidean 规范。取 $0<R\le R_0$，并假设

$$
\begin{gathered}
\|e_0\|\le R,\qquad \|E_0\|_F\le \frac1{8\beta},
\qquad \beta LR\le \frac1{16},\\
\beta\theta_k(M+LR/2)\le\frac1{16}\quad\text{对所有 }k,
\qquad \beta^2\sum_{k\ge0}\epsilon_k^2\le\frac1{256}.
\end{gathered}
$$

若 $L=0$，关于它的约束自动满足。因为 $\beta M\ge1$，强迫约束蕴含 $\theta_k\le1/16<1$。下面证明未有限终止时全部矩阵可逆、$\|E_k\|_F\le\Gamma$，并且 $\|e_{k+1}\|\le\|e_k\|/2$。

若当前误差矩阵在该界内，则如上一章，$B_k$ 可逆且 $\|B_k^{-1}\|\le4\beta/3$。泰勒估计 $\|F(x_k)-Je_k\|\le L\|e_k\|^2/2$，并且 $\|F(x_k)\|\le (M+LR/2)\|e_k\|$，因此

$$
\begin{aligned}
\|e_{k+1}\|
&\le\frac{4\beta}{3}(\Gamma+LR/2+\theta_k(M+LR/2))\|e_k\|\\
&\le\frac43\left(\frac14+\frac1{32}+\frac1{16}\right)\|e_k\|
=\frac{11}{24}\|e_k\|<\tfrac12\|e_k\|.
\end{aligned}
$$

于是新点仍在球中，割线估计合法。对迄今每步的平方账本，去掉非正项并累加，

$$
\|E_{k+1}\|_F^2
\le \|E_0\|_F^2+2L^2\sum_{i=0}^k\|e_i\|^2+2\sum_{i=0}^k\epsilon_i^2 .
$$

由已证明的误差逐步折半，$\sum_{i=0}^k\|e_i\|^2\le(4/3)R^2$，所以

$$
\beta^2\|E_{k+1}\|_F^2
\le \frac1{64}+\frac{8}{3\cdot256}+\frac2{256}
=\frac{13}{384}<\frac1{16}
=\beta^2\Gamma^2.
$$

由归纳建立全部结论。选择这些常数只是给出一个显式非空安全邻域，并非最优。若迭代某步满足 $F(x_k)=0$，Taylor 剩余结合 $\|J^{-1}\|L R/2<1$（若 $e_k\ne0$ 则 $1\le\beta LR/2$ 矛盾）说明球内该根就是 $x_*$。因此有限终止或误差折半收敛均满足求根目标。

值得注意，这里割线预算只要求 $\sum\epsilon_k^2$ 小，不要求 $\sum\epsilon_k$ 小。例如 $c/(k+1)^{3/4}$ 的平方可和但原序列和发散，取足够小 $c$ 仍可进入本定理。

## 132.4 超线性需要强迫参数消失

在上节条件下若无限进行，平方账本求和给

$$
\sum_{k\ge0}\frac{\|E_ks_k\|^2}{\|s_k\|^2}
\le\|E_0\|_F^2+2L^2\sum_{k\ge0}\|e_k\|^2+2\sum_{k\ge0}\epsilon_k^2<\infty.
$$

因此沿步长的方向误差趋零。又

$$
Je_{k+1}=Je_k-F(x_k)-E_k s_k+r_k,
$$

故当 $e_k\ne0$ 时，

$$
\frac{\|e_{k+1}\|}{\|e_k\|}
\le\beta\left[
\frac L2\|e_k\|+
\frac{\|E_ks_k\|}{\|s_k\|}\frac{\|s_k\|}{\|e_k\|}
+\theta_k(M+LR/2)\right].
$$

前两项趋零，因为 $\|s_k\|\le(3/2)\|e_k\|$。若还要求 $\theta_k\to0$，最后一项也趋零，得

$$
\boxed{\|e_{k+1}\|/\|e_k\|\longrightarrow0.}
$$

两种误差条件承担不同职责：平方可和割线误差维持矩阵近似的能量账本，消失的相对求解残差保证误差递推式的末项趋零。仅有固定小强迫参数可以给严格线性收敛，却不足以在所有允许的残差序列中保证超线性。

## 132.5 可观测求值精度与反例

若实际使用近似函数值 $\widetilde F_k$，且知道误差证书 $\|\widetilde F_k-F(x_k)\|\le\tau_k$，迭代线性系统的可观测残差为 $\widetilde r_k=B_ks_k+\widetilde F_k$，则 $\|r_k\|\le\|\widetilde r_k\|+\tau_k$。若

$$
\|\widetilde r_k\|\le a_k\|\widetilde F_k\|,\qquad
\tau_k\le b_k\|\widetilde F_k\|,\quad b_k<1 ,
$$

则由 $\|F(x_k)\|\ge(1-b_k)\|\widetilde F_k\|$ 得

$$
\|r_k\|\le \frac{a_k+b_k}{1-b_k}\|F(x_k)\|.
$$

这提供一种从可观测量构造强迫参数的方法。若割线取 $\widetilde y_k=\widetilde F_{k+1}-\widetilde F_k$，两次误差之差污染真实割线，故 $\|w_k\|\le\tau_{k+1}+\tau_k$。于是检查

$$
\frac{\tau_{k+1}+\tau_k}{\|s_k\|}\le\epsilon_k
$$

即可使用相对割线预算。如果某步未达到要求，数学证书需要更精确的函数值或不同更新策略；不能因为绝对误差已经很小就自动断言相对割线够准。上述推导没有声称任意黑箱评价都能以有限固定成本达到这些精度。

两个一维例子展示这些边界。令 $F(x)=x$、$J=1$、$x_*\!=0$。若 $B_k=1$（割线准确），$r_k=\theta x_k$ 且 $0<\theta<1$ 固定，则 $x_{k+1}=\theta x_k$。每步相对残差正是 $\theta$，矩阵始终准确，但收敛仅为线性。若反过来线性方程解算准确，而割线持续使用 $\widetilde y_k=(1+\delta)s_k$（固定 $\delta>0$），从 $B_0=1+\delta$ 出发，每步更新仍为 $B_k=1+\delta$，并有 $x_{k+1}=\delta x_k/(1+\delta)$。相对割线误差恒为 $\delta$，并非平方可和，因此也仅得到线性速率。这些反例并不声称本章的平方可和条件必要，但说明单纯以“误差小”为理由不能保证超线性。

## 习题

<div data-mb-exercise="ch132-ex01">

推导含噪割线的精确矩阵平方误差账本，并利用 Lipschitz Jacobian 得到相对污染的平方上界。

</div>

<div data-mb-exercise="ch132-ex02">

在第3节给定的数值常数下，严格归纳证明迭代误差折半、矩阵始终可逆及平方预算控制。

</div>

<div data-mb-exercise="ch132-ex03">

证明平方可和割线误差下的方向条件，以及强迫参数趋零时的 Q-超线性收敛。

</div>

<div data-mb-exercise="ch132-ex04">

从近似函数值的绝对误差证书和可观测线性系统残差推导真实强迫参数与相对割线误差控制。

</div>

<div data-mb-exercise="ch132-ex05">

分别计算固定非零强迫参数和固定相对割线污染的标量线性收敛反例；再给出一个平方可和但不绝对可和的相对污染预算。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十二章)
