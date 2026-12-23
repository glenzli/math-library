# 第十八章　噪声只占少数方向，尾界不必为所有维度买单

一批测量可能有上千个坐标，绝大多数坐标却只受很小的随机扰动。上一章的矩阵 Bernstein 界知道总方差沿各个方向有多大，但在取迹时仍为每个坐标付一份相同的代价。本章直接减去矩阵指数中与扰动无关的常数部分，再用一个偶函数同时处理谱的两端。保留下来的维数因子不再是坐标个数，而是总方差的迹除以最大方向方差，因此也能解释为什么很多弱方向不等于很多同样强的方向。

## 18.1　让没有波动的方向贡献零

设 $X_1,\ldots,X_n$ 为独立的中心化 Hermitian 随机矩阵，$\|X_i\|_{\rm op}\le R$ 几乎处处，$R>0$。设 $S=\sum_i X_i$，取一个非零确定的正半定矩阵 $V$ 满足 $\sum_i\mathbb E X_i^2\preceq V$，记
$$
v=\|V\|_{\rm op},\qquad r_{\rm eff}(V)=\operatorname{tr}(V)/v.
$$
$V$ 是一个方差代理；可以取实际方差矩阵，也可以取更易表达的上界。$1\le r_{\rm eff}(V)\le\operatorname{rank}(V)$，因为这是所有特征值与最大特征值之比的和，并非把其余谱凭空当作零。

**引理 18.1（减去常数迹）。** 对 $0<\theta<3/R$，令 $g(\theta)=\theta^2/[2(1-\theta R/3)]$。则
$$
\mathbb E\operatorname{tr}\big(\cosh(\theta S)-I\big)
\le r_{\rm eff}(V)\big(e^{g(\theta)v}-1\big).
\tag{18.1}
$$

**证明。** 直接沿用[第十七章](17_matrix_bernstein_and_covariance.md)命题 17.1 和定理 17.2 证明中的矩阵指数矩不等式，先不把方差压成最大特征值：分别对 $X_i$ 和 $-X_i$ 应用，均得 $\mathbb E\operatorname{tr}e^{\pm\theta S}\le\operatorname{tr}e^{g(\theta)V}$。这里使用的是迹指数关于半正定序的单调性，不是矩阵指数本身保持该序。取两个不等式的均值、减去 $\operatorname{tr}I$，左边就是 (18.1) 的左边。对 $V$ 的特征值 $0\le v_j\le v$，指数的凸性给
$$
e^{g(\theta)v_j}-1\le (v_j/v)(e^{g(\theta)v}-1).
$$
逐项相加得到结论。等于零的方差方向现在贡献的是零，而不是一。

## 18.2　同一个偶函数控制谱的两端

**定理 18.2（有效秩 Bernstein 界）。** 在上述条件下，对每个 $t>0$，
$$
\Pr\{\|S\|_{\rm op}\ge t\}
\le 4r_{\rm eff}(V)\exp\!\left[-\frac{t^2}{2(v+Rt/3)}\right].
\tag{18.2}
$$
若实际方差矩阵为零，则 $S=0$ 几乎处处，无须定义零矩阵的有效秩。

**证明。** $\cosh(\theta S)-I$ 正半定。若谱范数至少是 $t$，至少有一个特征值满足 $|\lambda|\ge t$，故其贡献至少为 $\cosh(\theta t)-1$。由 Markov 不等式和 (18.1)，概率至多为
$$
r_{\rm eff}(V)\frac{e^{g(\theta)v}-1}{\cosh(\theta t)-1}.
$$
令 $\theta=t/(v+Rt/3)$，则 $\theta<3/R$，而 $g(\theta)v=\theta t/2$。记 $u=\theta t$。若 $u\ge\log4$，则
$$
\cosh u-1=\tfrac12 e^u(1-e^{-u})^2\ge \tfrac{9}{32}e^u\ge\tfrac14e^u.
$$
故上界不超过 $4r_{\rm eff}(V)e^{-u/2}$。若 $u<\log4$，这个量大于一，所述不等式也成立。若实际方差为零，则所有 $\mathbb E\operatorname{tr}(X_i^2)=0$，而 $\operatorname{tr}(X_i^2)\ge0$，所以每一项几乎处处为零。

若 $V$ 的非零谱为 $9$ 和九个 $1$，则即便嵌在一千维的空间，也只有 $r_{\rm eff}(V)=2$，比实际秩十还小。若谱近乎平坦，有效秩接近秩，不能指望这一步大幅改进；两种尾界都可保留，实际使用时取数值较小者。

## 18.3　有界向量：把谱与迹一起带进样本量

**推论 18.3（依赖二阶矩有效秩的样本界）。** 设 $x_i\in\mathbb R^d$ 独立同分布、$\|x_i\|^2\le L$。取 $\Sigma=\mathbb E xx^{\mathsf T}\ne0$、$\widehat\Sigma=n^{-1}\sum_i x_ix_i^{\mathsf T}$。这两个量都是未减均值的二阶矩，在总体均值为零时就是对应的协方差估计。则
$$
\Pr\{\|\widehat\Sigma-\Sigma\|_{\rm op}\ge\varepsilon\}
\le 4r_{\rm eff}(\Sigma)\exp\!\left[
-\frac{n\varepsilon^2}{2(L\|\Sigma\|_{\rm op}+L\varepsilon/3)}
\right].
\tag{18.3}
$$

**证明。** 令 $X_i=x_ix_i^{\mathsf T}-\Sigma$。由于 $0\preceq x_ix_i^{\mathsf T}\preceq LI$ 与 $0\preceq\Sigma\preceq LI$，有 $\|X_i\|_{\rm op}\le L$。计算
$$
\mathbb E X_i^2
=\mathbb E(\|x_i\|^2 x_ix_i^{\mathsf T})-\Sigma^2\preceq L\Sigma .
$$
这里展开交叉项后用期望 $\mathbb E(x_ix_i^{\mathsf T})=\Sigma$，无需让每个秩一矩阵与 $\Sigma$ 交换。可用 $V=nL\Sigma$ 作代理；其谱范数是 $nL\|\Sigma\|_{\rm op}$，有效秩仍为 $r_{\rm eff}(\Sigma)$。代 $t=n\varepsilon,R=L$ 入 (18.2)，得到结论。若 $\Sigma=0$，向量本身几乎处处为零。

[下一章](19_hilbert_covariance_and_fourth_moment_truncation.md)把这里有限的迹量带到函数数据的 Hilbert 空间，并在样本长度没有确定上界时改用截断。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1（坐标很多，强方向很少）。** 一千维方差代理的谱是 $9$、九个 $1$、其余为零。求实际秩、有效秩，并比较第十七章谱范数 Bernstein 界与 (18.2) 的前置因子（保持 $v$ 与 $R$ 相同）。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2（去掉常数项究竟省了多少）。** 设 $V$ 的谱为 $2,1,0,\ldots,0$。对任意 $\lambda>0$，比较 $\operatorname{tr}(e^{\lambda V}-I)$ 与 $r_{\rm eff}(V)(e^{\lambda\|V\|_{\rm op}}-1)$，直接写出两者的差，并说明何时不等式是严格的。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3（非均匀的坐标抽样）。** $x=\sqrt L\,\epsilon e_J$，$\epsilon$ 是独立公平符号，$J=j$ 的概率为 $p_j$。求 $\Sigma$、单项矩阵方差及 $r_{\rm eff}(\Sigma)$，并用各坐标被抽到的次数写出误差谱范数。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4（把相对精度换成样本量）。** 令 $s=\|\Sigma\|_{\rm op}>0$。用 (18.3) 给出使谱范数误差不超过 $\eta s$（失败概率至多 $\delta$）的充分样本量。对 $L=16,s=4,r_{\rm eff}=4,\eta=1/2,\delta=0.05$，给出满足该式的最小整数。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5（放宽代理不一定让有效秩变大）。** 设实际方差是 $\operatorname{diag}(2,1)$。举两个均在半正定序上支配它的对角代理，使一个的有效秩变大、另一个变小。为什么不能仅以有效秩选方差代理？

</div>
