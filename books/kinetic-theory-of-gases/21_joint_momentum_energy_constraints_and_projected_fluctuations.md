# 第二十一章　总速度和总能量同时固定时，经验观测失去哪两个涨落方向

第20章的球面模型只有一个严格的总能量约束，所以经验速度平方没有涨落，但经验速度均值仍可波动。在更贴近中心参考系的平衡模型中，还常要求总动量固定；对于一组等质量的一维速度，可在共同参考系下规定它们的总和为零。此时均匀平衡分布不再是整个能量球面的均匀分布，而是能量球面与总和为零超平面的交集。可以用先扣去高斯样本均值、再按中心能量归一化的方法构造这一分布，并证明经验观测的中心极限方差中恰删除两条相互正交的涨落方向。

## 21.1 超平面中的均匀能量球面

考虑 $N\ge2$ 个等质量标量速度坐标，定义约束集合
$$
 \mathcal S_N=\left\{v\in\mathbb R^N:
 \sum_{i=1}^N v_i=0,\quad\sum_{i=1}^N v_i^2=N\right\}.
$$
这是 $N-1$ 维线性超平面内半径 $\sqrt N$ 的球面。给定独立标准高斯样本 $G_i$，记
$$
 \bar G_N=\frac1N\sum_iG_i,\quad
 Q_N^{\rm c}=\frac1N\sum_i(G_i-\bar G_N)^2,\quad
 V_i=\frac{G_i-\bar G_N}{\sqrt{Q_N^{\rm c}}}.
 \tag{21.1}
$$
分母几乎必然严格正，因为连续独立高斯变量全部相等的事件概率为零。

**命题 21.1（双约束均匀分布及精确二阶矩）。** $V$ 服从 $\mathcal S_N$ 上归一化均匀球面测度。它的各坐标均值为零，二阶协方差为
$$
 \mathbb E V_i^2=1,\qquad
 \mathbb E V_iV_j=-\frac1{N-1}\quad(i\ne j).
 \tag{21.2}
$$
在 $N\to\infty$ 时，对固定的 $k$，前 $k$ 个坐标联合趋于 $k$ 维独立标准高斯分布。

**证明。** 令 $\mathbf 1=(1,\ldots,1)^{\mathsf T}$、$P=I-\mathbf1\mathbf1^{\mathsf T}/N$。这是到总和为零的超平面的正交投影，且 $PG=G-\bar G_N\mathbf1$。在该超平面的任意正交规范基中，$PG$ 的坐标仍为独立标准高斯，因为它们由标准高斯向量作正交变换并取部分坐标得到。按第19章的极坐标方向论证，归一化为长度 $\sqrt N$ 后在该超平面的球面上均匀分布，恰是 (21.1)。

由同时改变全部坐标符号的对称性，坐标均值为零。均匀分布在任意坐标排列下不变，而且 $\sum_i V_i^2=N$ 恒成立，故 $\mathbb E V_i^2=1$。记不同坐标的共同二阶矩为 $c$，将 $\sum_iV_i=0$ 的平方取期望，得 $N+N(N-1)c=0$，即为 (21.2)。等价地协方差矩阵为 $(N/(N-1))P$。最后将不同 $N$ 的表示用同一个无限独立高斯序列耦合。大数律给 $\bar G_N\to0$ 及 $Q_N^{\rm c}=N^{-1}\sum G_i^2-\bar G_N^2\to1$ 几乎必然。因此任意固定的前 $k$ 个 $V_i$ 在此耦合下都趋于相应的 $G_i$，得到联合分布收敛。

这再次说明固定有限个坐标的渐近独立性并不足以推断由全部 $N$ 个坐标构成的经验统计量的中心极限。

## 21.2 经验矩的双约束修正

取固定实系数多项式 $\varphi$，定义
$$
 A_N(\varphi)=\frac1N\sum_{i=1}^N\varphi(V_i),\qquad
 m_\varphi=\mathbb E\varphi(G),\qquad
 l_\varphi=\mathbb E\varphi'(G),\qquad
 k_\varphi=\mathbb E[G\varphi'(G)],
$$
其中 $G\sim\mathcal N(0,1)$。$k_\varphi$ 与第20章相同，$l_\varphi$ 则描述微小共同速度平移对观测的平均影响。

**定理 21.2（总和、能量双约束下的经验中心极限）。** 在 (21.1) 的均匀平衡模型中，
$$
 \sqrt N(A_N(\varphi)-m_\varphi)
 \xrightarrow{\ \mathrm d\ }\mathcal N(0,\widetilde\Sigma_\varphi)
$$
其中
$$
 \begin{aligned}
 \widetilde\Sigma_\varphi
 &=\operatorname{Var}\left(\varphi(G)-l_\varphi G-\tfrac12k_\varphi(G^2-1)\right)\\
 &=\operatorname{Var}\varphi(G)-l_\varphi^2-\tfrac12k_\varphi^2 .
 \end{aligned}
 \tag{21.3}
$$
两条删去方向分别与总速度和总平方和的约束对应。

**证明。** 令 $Q_N=N^{-1}\sum_iG_i^2$。二阶矩估计给 $\bar G_N=O_p(N^{-1/2})$、$Q_N-1=O_p(N^{-1/2})$，从而
$$
 Q_N^{\rm c}=Q_N-\bar G_N^2,\qquad
 Q_N^{\rm c}-1=(Q_N-1)+O_p(N^{-1}).
$$
对固定多项式 $\varphi(x)=\sum_{j=0}^d c_jx^j$，有
$$
 A_N(\varphi)=\sum_{j=0}^dc_j (Q_N^{\rm c})^{-j/2}
     \frac1N\sum_i(G_i-\bar G_N)^j .
$$
下列展开只需要有限个经验高斯矩：由二项式定理，
$$
 \frac1N\sum_i(G_i-\bar G_N)^j=
 M_{j,N}-j\bar G_N M_{j-1,N}+O_p(N^{-1})
$$
（$j=0$ 时线性项取零），因为余项都含至少两个 $\bar G_N$ 因子，其余经验矩由大数律为 $O_p(1)$。同样在概率趋一的 $|Q_N^{\rm c}-1|\le1/2$ 事件内作一阶 Taylor 展开，
$$
 (Q_N^{\rm c})^{-j/2}=1-\tfrac j2(Q_N-1)+O_p(N^{-1}).
$$
将两式乘起来并求和，两个小量的交叉项也是 $O_p(N^{-1})$，得
$$
 A_N(\varphi)=\frac1N\sum_i\varphi(G_i)
 -\bar G_N\frac1N\sum_i\varphi'(G_i)
 -\frac{Q_N-1}2\frac1N\sum_iG_i\varphi'(G_i)
 +O_p(N^{-1}).
$$
再将两种经验导数平均值分别替换为 $l_\varphi,k_\varphi$，替换误差与相应的小量相乘均是 $O_p(N^{-1})$。于是
$$
 \begin{aligned}
 \sqrt N\,[A_N(\varphi)-m_\varphi]
 &=N^{-1/2}\sum_{i=1}^N[\varphi(G_i)-m_\varphi-l_\varphi G_i
       -\tfrac12k_\varphi(G_i^2-1)]+o_p(1).
 \end{aligned}
$$
右边普通独立同分布和的每项都中心化且方差有限，由中心极限定理与 Slutsky 定理，得 (21.3) 第一个方差式。

最后对正态密度分部积分，
$$
 l_\varphi=\mathbb E[G\varphi(G)],\qquad
 k_\varphi=\mathbb E[(G^2-1)\varphi(G)];
$$
第二个等式已在第20章得到。两个中心变量 $G$ 与 $G^2-1$ 相互正交，因为奇数阶正态矩为零，其方差分别为一、二。因此从 $\varphi(G)-m_\varphi$ 中删去的两项正好是到这两条正交方向的联合投影，剩余方差为原方差减去 $l_\varphi^2$ 及 $k_\varphi^2/2$，即得第二个式子。

证明具体使用一组等质量标量速度与两条精确约束。更普遍的质量权重、不等维速度或相互作用能量可能需要不同的约束梯度和协方差，不能不加分析地使用相同的两个投影系数。

## 21.3 两个投影方向及 Hermite 多项式

第20章能量球的中心极限方差为 $\operatorname{Var}\varphi-k_\varphi^2/2$；再加固定总和约束后，多减去 $l_\varphi^2$。比如对于 $\varphi(x)=x$，$m=0,l=1,k=0$，所以现在方差为零。这不是近似的巧合：总和约束强制经验均值为零。对 $\varphi(x)=x^2$，$m=1,l=0,k=2$，经验平方恒为一，两模型中心极限方差均为零。

**例 21.3（三阶与四阶经验统计）。** 对 $\varphi(x)=x^3$，有
$$
 m=0,\quad l=\mathbb E(3G^2)=3,\quad k=\mathbb E(3G^3)=0.
$$
原独立高斯观测的方差 $\operatorname{Var}(G^3)=15$，仅固定能量时仍为15；现在扣除 $3^2$，剩余中心极限方差为六。修正变量为 $G^3-3G$，这正是标准正态下与低阶中心变量正交的三阶 Hermite 多项式。对 $\varphi(x)=x^4$，$l=\mathbb E(4G^3)=0$、$k=12$，所以双约束下四阶的中心极限方差仍为24，与第20章相同。由于能量方向的删除已经发生，额外的总和约束不再削减这个偶观测的方差。

**推论 21.4（有限组观测的双约束联合协方差）。** 对固定多项式组 $\varphi_1,\ldots,\varphi_r$，中心化经验观测乘 $\sqrt N$ 后趋于中心多元正态，其协方差元素为
$$
 \widetilde\Sigma_{ij}
 =\operatorname{Cov}(\varphi_i(G),\varphi_j(G))
 -l_{\varphi_i}l_{\varphi_j}-\tfrac12k_{\varphi_i}k_{\varphi_j}.
$$

**证明。** 任意线性组合仍为固定多项式，三个量 $m,l,k$ 对多项式都线性。将组合代入 (21.3)，展开其方差即给上述矩阵的二次型；该矩阵是投影修正后变量组的协方差矩阵，必非负。由 Cramér–Wold 定理得到联合收敛。

约束投影的视角解释了为何有些观测不受额外约束影响，而另一些观测的涨落可以完全消失。它给出的是微正则均匀平衡下固定次数多项式统计量的中心极限，不是关于任意非平衡动力学弛豫速度的结论，也没有把所有高维概率分布都视为同一种球面模型。

## 21.4 习题

<div data-mb-exercise="ch21-ex01">

**21.1** 当 $N=4$ 时，写出双约束模型 $V$ 的完整 $4\times4$ 协方差矩阵，核对该矩阵将全一向量映为零。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 对 $\varphi(x)=x$ 与 $\varphi(x)=x^2$，计算定理21.2 中的所有系数和方差，并用有限样本约束直接检查。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 对 $\varphi(x)=x^3$，写出修正变量 $G^3-3G$ 并直接核对其方差为六，比较仅固定能量时的方差。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 取 $\varphi_1(x)=x^3-3x$、$\varphi_2(x)=x^4-6x^2+3$，证明二者对两约束方向都正交，并求双约束模型对应联合中心极限的协方差矩阵。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 令 $\varphi(x)=x^2+x^3$，计算双约束下中心极限的均值和方差；再与只固定能量的模型相比，指出额外删去的涨落部分。

</div>

[查看习题解答](SOLUTIONS.md#第二十一章)
