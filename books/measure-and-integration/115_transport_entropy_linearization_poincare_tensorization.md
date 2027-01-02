# 第一百一十五章　平方运输熵不等式的线性化与 Poincaré 不等式的张量化

运输熵界是对两个概率的非线性距离限制，而 Poincaré 不等式是对单个概率的局部二次扰动限制。两者的关系不只是类比：在 Euclidean 空间，把平方成本的下确界卷积在小势函数处展开，会直接产生方差与梯度能量的比较。这一过程同时解释一次运输与平方运输的不同信息量。

## 115.1 平方成本指数界中的微扰

设 $\mu$ 为 $\mathbb R^d$ 上具有有限二阶矩的 Borel 概率，记 $\mu f=\int f\,d\mu$。若对一切有限二阶矩概率 $\nu$ 有
$$
W_2(\nu,\mu)^2\le2C H(\nu|\mu)
$$
（$C>0$），称 $\mu$ 满足 $T_2(C)$。给定有界光滑函数 $g$，其中 $g$、$\nabla g$、$\nabla^2g$ 都有界，令
$$
Q_C(\epsilon g)(x)=\inf_{y\in\mathbb R^d}
\left(\epsilon g(y)+\frac{|x-y|^2}{2C}\right).
$$
因代价二次增长，且 $g$ 有界连续，极小值能够取得。该函数有界且 Lipschitz：换元 $y=x+h$，每一候选表示为 $\epsilon g(x+h)+|h|^2/(2C)$，共同 Lipschitz 常数 $\epsilon\|\nabla g\|_\infty$（这里先取 $\epsilon>0$），取下确界仍保持同样常数。

对于任意耦合 $\pi$，逐点有 $Q_C(\epsilon g)(x)-\epsilon g(y)\le|x-y|^2/(2C)$。取 $\nu,\mu$ 为边际再对耦合极小化，
$$
\nu Q_C(\epsilon g)-\epsilon\mu g\le W_2(\nu,\mu)^2/(2C)\le H(\nu|\mu).
$$
取概率 $d\nu=e^{Q_C(\epsilon g)}d\mu/(\mu e^{Q_C(\epsilon g)})$，因密度有界，$\nu$ 仍有有限二阶矩。将此概率的熵直接代入上式，得到
$$
\log\mu\exp(Q_C(\epsilon g))\le\epsilon\mu g.
$$
这里没有要求 $\mu$ 的支撑凸、连通或绝对连续；也不需要在非紧空间完整引用第113章的最优运输对偶。

令 $L=\|\nabla g\|_\infty$、$B=\|\nabla^2g\|_\infty$（矩阵算子范数）。若 $x+h$ 是极小值点，与候选 $h=0$ 比较，
$$
\frac{|h|^2}{2C}\le\epsilon(g(x)-g(x+h))\le\epsilon L|h|,
$$
于是 $|h|\le2C\epsilon L$。Taylor 展开余项不超过 $B|h|^2/2$，故在极小点
$$
\epsilon g(x+h)+\frac{|h|^2}{2C}
=\epsilon g(x)+\epsilon\nabla g(x)\cdot h+\frac{|h|^2}{2C}+O(\epsilon^3),
$$
且余项一致于 $x$。配方给右侧二次部分的最小值为 $-C\epsilon^2|\nabla g(x)|^2/2$，得到一致下界。另一方面代入候选 $h=-C\epsilon\nabla g(x)$，同一 Taylor 余项给一致上界。因此
$$
Q_C(\epsilon g)(x)
=\epsilon g(x)-\frac{C\epsilon^2}{2}|\nabla g(x)|^2+O(\epsilon^3).
$$
将其代入指数并取对数（函数及余项一致有界），
$$
\begin{aligned}
\log\mu e^{Q_C(\epsilon g)}
&=\log\left(1+\epsilon\mu g+\frac{\epsilon^2}{2}\mu(g^2-C|\nabla g|^2)+O(\epsilon^3)\right)\\
&=\epsilon\mu g+\frac{\epsilon^2}{2}\left(\operatorname{Var}_\mu g-C\mu|\nabla g|^2\right)+O(\epsilon^3).
\end{aligned}
$$
与指数界比较，除以 $\epsilon^2/2$ 并趋零，得到
$$
\boxed{\operatorname{Var}_\mu g\le C\int|\nabla g|^2d\mu.}
$$
这就是 $T_2(C)$ 蕴涵同常数的（环境空间梯度意义下）Poincaré 不等式。任意支撑上仍然成立，若进一步有 Sobolev 结构，可通过其相应的稠密性和闭性扩大函数类；这里首先不对一般奇异测度的弱导数作未经定义的断言。

## 115.2 从对数 Sobolev 线性化及一次运输的局限

记 $\operatorname{Ent}_\mu h=\mu(h\log h)-(\mu h)\log(\mu h)$，$h\ge0$。若有 $\operatorname{Ent}_\mu(f^2)\le2C\mu|\nabla f|^2$，取 $f=1+\epsilon g$（有界 $g$，$\epsilon$ 充分小），直接利用 $u\log u$ 在 $1$ 附近的展开：
$$
\operatorname{Ent}_\mu((1+\epsilon g)^2)=2\epsilon^2\operatorname{Var}_\mu g+O(\epsilon^3).
$$
右侧梯度能量为 $2C\epsilon^2\mu|\nabla g|^2$。同样得到 Poincaré 常数 $C$。所以对数 Sobolev 和平方运输熵都保留这一局部二次信息。

一次运输熵 $W_1^2\le2C H$ 则由第113章的中心化指数界，在小参数处只直接给 $\operatorname{Var}_\mu g\le C\,\operatorname{Lip}(g)^2$，不是对梯度局部能量的积分。这个区别不能忽略。例如 $\mu=(\delta_0+\delta_1)/2$ 在 $\mathbb R$ 上满足 $T_1(1/4)$：任意有限熵概率必支撑在两点上，熵与距离按第113章计算。取 $g(x)=\cos(\pi x)$，有 $\operatorname{Var}_\mu g=1$，但 $g'(0)=g'(1)=0$，能量为零。不可能有有限常数 Poincaré 不等式。这也说明在一般支撑的测度上，明确采用何种梯度结构是实质条件；这里明确采用实函数的环境 Euclidean 导数。

## 115.3 方差的张量化与锐常数

现在直接从 Poincaré 出发，不再假定运输或熵条件。设各因子 $\mu_i$ 位于 $\mathbb R^{d_i}$，在有界 $C^2$ 函数及其有界一二阶导数类上满足常数 $C_i$ 的 Poincaré 不等式，$i=1,\ldots,n$。对两个独立因子及有界光滑 $F(x,y)$，方差分解恒等式为
$$
\operatorname{Var}_{\mu_1\otimes\mu_2}F
=\int\operatorname{Var}_{\mu_1}(F(\cdot,y))d\mu_2(y)
+\operatorname{Var}_{\mu_2}\left(\int F(x,\cdot)d\mu_1(x)\right).
$$
第一项按 $\mu_1$ 的不等式控制，第二项按 $\mu_2$ 的不等式控制。平均后的函数可以在积分下微分，因二阶导数也有界；由 Jensen，
$$
\left|\nabla_y\int F(x,y)d\mu_1(x)\right|^2\le\int|\nabla_y F(x,y)|^2d\mu_1(x).
$$
因此对有限个因子归纳，得到更精确的各块能量界
$$
\operatorname{Var}_{\otimes_i\mu_i}F
\le\sum_{i=1}^n C_i\int|\nabla_i F|^2d(\otimes_j\mu_j)
\le\max_i C_i\int|\nabla F|^2d(\otimes_j\mu_j).
$$
取每个因子的最优常数 $C_i^*$（若不存在有限常数记为无穷）；选只依赖第 $i$ 块的试验函数，可知积测度的最优常数不小于 $C_i^*$，而上述证明给出相反方向。于是只要每个因子的最优常数有限，乘积的最优常数恰为 $\max_i C_i^*$。不需要各因子都能取得等号，近极值函数已经足够。

这个结论与平方运输熵张量化的常数行为一致。但证明只用了方差的正交分解以及凸性 Jensen，而没有任何耦合。它因而可用于没有已知运输结构、但有局部能量控制的问题。

## 115.4 Lipschitz 映射的稳定性及尺度

若 $\mu$ 有 Poincaré 常数 $C$，$\Phi:\mathbb R^d\to\mathbb R^k$ 为 $C^2$ 映射，其一二阶导数有界，并且 $\sup_x\|D\Phi(x)\|\le L$，则推前概率 $\eta=\Phi_\#\mu$ 有常数 $CL^2$。事实上，对测试函数 $g$，
$$
\operatorname{Var}_\eta g=\operatorname{Var}_\mu(g\circ\Phi)
\le C\int |D\Phi(x)^T\nabla g(\Phi(x))|^2d\mu(x)
\le CL^2\int|\nabla g|^2d\eta.
$$
复合仍满足有界一二阶导数要求，由链式法则可核对。平移及非零标量缩放 $\Phi(x)=ax+b$ 的情形有逆映射，分别应用不等式可知最优常数恰乘 $a^2$。因此方差控制的尺度也是长度平方。这些工具将在下一章用于推导谱隙所带来的指数集中，再显示它不必具有运输熵的高斯尾部强度。

## 习题

<div data-mb-exercise="ch115-ex01">

不引用非紧空间的运输对偶，证明 $T_2(C)$ 对有界光滑 $g$ 蕴涵 $\log\mu e^{Q_C(\epsilon g)}\le\epsilon\mu g$。

</div>
<div data-mb-exercise="ch115-ex02">

证明下确界卷积的一致二阶展开，并从指数界推出与运输常数相同的 Poincaré 不等式。

</div>
<div data-mb-exercise="ch115-ex03">

计算对数 Sobolev 小扰动的熵展开；说明为何 $T_1(1/4)$ 的两点概率不能具有任何有限的环境梯度 Poincaré 常数。

</div>
<div data-mb-exercise="ch115-ex04">

证明方差的二因子分解及 $n$ 因子张量化，包括存在有限最优常数时乘积最优常数的精确值。

</div>
<div data-mb-exercise="ch115-ex05">

证明光滑 Lipschitz 推前的 Poincaré 常数界与平移缩放的精确常数变换。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
