# 第五十一章　有限有效维正曲率如何迫使空间闭合，又为何光滑权重无法达到虚拟维数的最大直径

上一章由径向 Riccati 不等式导出了有限有效维的 Laplace 比较与体积比较。类似普通 Bonnet–Myers 定理，正的有限维 Bakry–Émery Ricci 下界限制最短测地线的长度。真实维数严格小于有效维数时，指标型估计出现额外的平方项；在光滑权重情形，该项排除模型直径的等号。

## 51.1 沿最短段的有限维权重平方

令 $(M^n,g)$ 完备连通且无边界，$f\in C^\infty(M)$；设 $N>n\ge2$ 为有限实数，$d=N-n>0$，假定

$$
 \operatorname{Ric}_f^N\ge(N-1)\kappa g,\qquad \kappa>0.
 \tag{51.1}
$$

设 $\gamma:[0,\ell]\to M$ 是单位速度最短测地线。记 $q(t)=(f\circ\gamma)'(t)$，沿它取 $n-1$ 个平行正交单位法向场 $E_j$。对任意光滑实值试探函数 $\phi$ 满足 $\phi(0)=\phi(\ell)=0$，令 $V_j=\phi E_j$。最短段的指标型非负，且第十四、十七章的公式给

此处 $\ell>0$，平行法向标架沿测地线存在，并由平行移动保持与测地线速度的正交性。

$$
 0\le\sum_{j=1}^{n-1}I(V_j,V_j)
 =\int_0^\ell[(n-1)\phi'^2-\operatorname{Ric}(\gamma',\gamma')\phi^2]\,dt.
 \tag{51.2}
$$

由加权曲率定义，

$$
 \operatorname{Ric}(\gamma',\gamma')=
 \operatorname{Ric}_f^N(\gamma',\gamma')-q'+q^2/d.
$$

代入 (51.2) 并分部积分 $\int q'\phi^2=-2\int q\phi\phi'$，边界项为零；配方得到

$$
 \boxed{
 \begin{aligned}
 0&\le\sum_j I(V_j,V_j)\\
  &\le (N-1)\int_0^\ell(\phi'^2-\kappa\phi^2)\,dt
      -\frac1d\int_0^\ell(q\phi+d\phi')^2\,dt.
 \end{aligned}}
 \tag{51.3}
$$

式 (51.3) 中的非正平方项由权重的一阶导数、分部积分所得混合项及 $d\phi'^2$ 共同构成。

## 51.2 加权 Bonnet–Myers 及严格直径界

**定理 51.1。** 在 (51.1) 条件下，$M$ 紧，其基本群有限，并有

$$
 \boxed{\operatorname{diam}M<\frac{\pi}{\sqrt\kappa}.}
 \tag{51.4}
$$

**证明。** 若某最短段长度 $\ell>\pi/\sqrt\kappa$，取 $\phi=\sin(\pi t/\ell)$。则第一项为

$$
 (N-1)\int_0^\ell(\phi'^2-\kappa\phi^2)\,dt
  =\frac{(N-1)\ell}{2}(\pi^2/\ell^2-\kappa)<0,
$$

第二项非正，矛盾。由完备性，任意两点可由最短段连接，因此 $\operatorname{diam}M\le\pi/\sqrt\kappa$，并由 Hopf–Rinow 定理得到 $M$ 紧。

若某最短段长度正好 $\ell=\pi/\sqrt\kappa$，取同一试探函数，第一项为零。式 (51.3) 要求平方积分为零；其被积函数连续，所以每个 $0<t<\ell$ 上有

也可直接从端点排除平方项恒零：$q$ 连续且 $\phi(0)=0$、$\phi'(0)=\sqrt\kappa$，所以 $(q\phi+d\phi')(0)=d\sqrt\kappa>0$，由连续性平方积分严格为正。

$$
 (f\circ\gamma)'=q=-d\,\phi'/\phi=-d\sqrt\kappa\cot(\sqrt\kappa\,t).
$$

积分得到

$$
 f(\gamma(t))=b-d\log\sin(\sqrt\kappa\,t)
 \tag{51.5}
$$

其中 $b$ 为常数。由于 $d>0$，右端在 $t\downarrow0$ 时趋于正无穷，与 $f$ 的光滑性矛盾。因此任意两点的距离严格小于 $\pi/\sqrt\kappa$。紧致性保证直径由某对点达到，故得 (51.4)。

在万有覆叠上取拉回度量及权重，完备性和 (51.1) 在局部等距提升下保持。由同一证明，万有覆叠也紧。离散闭纤维在紧空间为有限集，而基点纤维与基本群的元素一一对应，故基本群有限。证毕。

拉回度量的完备性可从测地线提升得到：其测地线投影为底上的测地线，后者可延拓至整个实轴，路径提升性质再给出覆盖空间上的延拓。由 Hopf–Rinow 定理可用测地完备性推出度量完备性。

若曲率下界表示为 $K>0$ 即 $\operatorname{Ric}_f^N\ge Kg$，令 $\kappa=K/(N-1)$，则直径上界写为 $\pi\sqrt{(N-1)/K}$。严格不等式排除了每个满足假设的光滑有限维空间的等号情形，但本证明没有给出独立于其他参数的统一定量改进。

## 51.3 虚拟模型权重为何在端点奇异

等号方程 (51.5) 形式上给出测度因子

$$
 e^{-f(\gamma(t))}=e^{-b}\sin(\sqrt\kappa\,t)^{N-n}.
 \tag{51.6}
$$

若非加权球面的径向 Jacobian 与 $s_\kappa(t)^{n-1}$ 成正比，则乘以 (51.6) 后，所得密度与 $s_\kappa(t)^{N-1}$ 成正比。两个模型端点处的权值退化为零，由此在真实维数 $n$ 下得到有效维数 $N$ 的径向密度。然而 $f$ 在端点发散，该模型不属于定理的光滑正权密度假设。

普通 Bonnet–Myers 情形 $f$ 常值、曲率参数对应的维数为 $N=n$，没有这个额外平方，也没有 (51.5) 里的端点奇异要求；常曲率圆球能够达到普通直径上界。

## 51.4 有限维假设为何不可删除

在欧氏 $\mathbb R^n$ 上取

$$
 f(x)=\frac{\lambda}{2}|x|^2,\qquad \lambda>0.
$$

普通 Ricci 为零，Hessian 为 $\lambda I$，所以无穷有效维曲率 $\operatorname{Ric}_f=\lambda g$ 处处正。但欧氏距离仍无限直径，空间也不紧。这说明仅正的无穷维 Bakry–Émery 曲率不推出 Bonnet–Myers。对有限 $N>n$ 则有

$$
 \operatorname{Ric}_f^N=\lambda I
     -\frac{\lambda^2}{N-n}\,x\otimes x .
 \tag{51.7}
$$

在径向单位方向的特征值为 $\lambda-\lambda^2|x|^2/(N-n)$，当 $|x|\to\infty$ 时下降为负无穷；故同一 Gaussian 空间并不满足任何正的全局有限维下界。定理 51.1 并不与 Gaussian 空间的正谱隙和对数 Sobolev 不等式冲突，第四十九章的非紧 Gaussian 模型直接给出显式热流和对数 Sobolev 等号；紧流形上的谱隙证明不能仅凭曲率下界原样移植到所有非紧流形。

## 51.5 圆球常权与比较全局化

设 $M=S^n(R)$ 是半径 $R$ 的标准圆球，$f$ 常值。则 $\operatorname{Ric}_f^N=(n-1)g/R^2$，可取 (51.1) 中最大的 $\kappa$ 为

$$
 \kappa=\frac{n-1}{(N-1)R^2}.
$$

实际直径为 $\pi R$，而模型上界为 $\pi R\sqrt{(N-1)/(n-1)}>\pi R$。此例表明，即使权函数不变，增大有效维数也可能减弱比较估计。

另一方面，由定理 51.1 已经知道 $\kappa>0$ 时所有真实球在半径达到模型端点 $b_\kappa=\pi/\sqrt\kappa$ 之前某个半径就已充满 $M$。因此可以将上一章的 $V_{N,\kappa}(R)$ 在 $R\ge b_\kappa$ 延长为常量 $\int_0^{b_\kappa}s_\kappa^{N-1}$；实际球体积也恒等于 $\mu(M)$。利用 (50.9) 及在模型端点的连续极限，体积比非增性就延伸到所有正半径，而无需越过 $s_\kappa=0$ 继续写径向 Riccati 比较。

当 $R=b_\kappa$ 时，因为 $\operatorname{diam}M<b_\kappa$，在其左侧邻域内实际球已等于整个流形，模型积分的连续性使体积比有相同的左极限。对更大的半径，分子分母均为常数。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 从 (51.2) 直接推导 (51.3)，明确 $q'\phi^2$ 分部积分的符号及配方中的维数系数。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 若 $N=6,\operatorname{Ric}_f^N\ge5g$ 且真实维数 $n=3$，求直径上界，并证明长度恰为上界的最短段会给出一个发散的权函数。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 对 $S^3(2)$ 上的常权取有效维数 $N=9$，求定理中最大的 $\kappa$、模型上界及实际直径，计算上界与实际直径之比。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 在 $\mathbb R^4$ 上取 $f(x)=|x|^2$，$N=8$。计算 $\operatorname{Ric}_f$ 与 $\operatorname{Ric}_f^N$ 的径向特征值，找出何时有限维张量不再正定。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 假设 $N=4,\kappa=1$，已知 $\mu(B(o,\pi/2))=a>0$，用全局化后的 (50.9) 给出 $\mu(M)$ 的上界，并精确计算模型积分之比。

</div>

[查看本章题解](SOLUTIONS.md#第五十一章)
