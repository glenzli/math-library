# 第一百四十六章 不同部件分拆主体块的 Gaussian 密度校正与系综差异

上一章说明当一组观测的缩放方差消失时，精确固定两个整数约束不会改变其整个配置的渐近分布。但是对一个固定温度区间内的全部格点，观测本身已承担宏观约束波动的一部分，不再与条件事件解耦。本章利用同一局部极限公式，求出主体块原 Gibbs 概率的显式渐近密度校正，并定量说明该区域的条件律为什么与原产品律存在非消失的总变差距离。

## 146.1 温度区间分块及两个协方差

保持第145章 Gibbs 模型和中心目标条件 $c_t\to0$，$b\to b_0$ 留在固定紧区间内。取一个固定温度区间 $[u,v]$，$0\le u<v<\infty$，观察索引集

$$
I_t=\{j\ge1:u\le tj\le v\},\qquad J_t=\mathbb N\setminus I_t .
$$

记 $W_I=(K_I,X_I)$、$W_J=(K_J,X_J)$ 为块整数和，中心缩放向量 $Y_I=(\sqrt t(K_I-\mathbb EK_I),t^{3/2}(X_I-\mathbb EX_I))^T$，$Y_J$ 同理。定义

$$
\Sigma_I=\int_u^v e(x)e(x)^Tq_{b_0}(x)dx,\qquad
\Sigma_J=\int_{[0,\infty)\setminus[u,v]}e(x)e(x)^Tq_{b_0}(x)dx
$$

（端点属何边不影响积分），其中 $e(x)=(1,x)^T$、$q_b=p_b(1-p_b)$。两矩阵均严格正定：非零仿射函数在任何长度正的区间上不可能平方积分为0，且 $q_b>0$；对于补集，可在 $v+1$ 以后任取正长度区间应用这个论证。两者之和为完整 $\Sigma=\Sigma_{b_0}$。

按第139章 Riemann 和估计，两部分的缩放协方差分别趋向 $\Sigma_I,\Sigma_J$。同样的三阶矩小量与联合特征函数展开给 $Y_I\to\mathcal N(0,\Sigma_I)$、$Y_J\to\mathcal N(0,\Sigma_J)$ 的原 Gibbs 弱极限，而且原概率下两部分独立。补集 $J_t$ 包含 $tj$ 在 $[v+1,v+3]$ 内的完整连续长度 $L_t=\lfloor1/t\rfloor$ 的块，故第145章的移位块局部极限定理对此 $\Sigma_J$ 适用。

## 146.2 微观配置的渐近 Gaussian 密度权

观察配置 $\mathcal O_t=(\xi_j)_{j\in I_t}$，其条件密度仍为精确比值

$$
Z_t(\mathcal O_t)=\frac{\mathbb P(K_J=k-K_I,X_J=n-X_I)}{\mathbb P(E_t)}.
$$

由于目标中心偏移为 $c_t=(\sqrt t(k-\mathbb EK),t^{3/2}(n-\mathbb EX))^T$，分子中的缩放中心目标是 $c_t-Y_I$。由第145章的统一局部式及全体局部式，

$$
\begin{aligned}
&t^{-2}\mathbb P(K_J=k-K_I,X_J=n-X_I)=g_{\Sigma_J}(c_t-Y_I)+o(1),\\
&t^{-2}\mathbb P(E_t)=g_\Sigma(0)+o(1).
\end{aligned}
$$

第一行误差在所有配置上统一，且 Gaussian 密度在全平面有界、一致连续；分母极限严格正。因此设

$$
\boxed{
R(y)=\frac{g_{\Sigma_J}(-y)}{g_\Sigma(0)}
=\sqrt{\frac{\det\Sigma}{\det\Sigma_J}}
\exp[-\tfrac12y^T\Sigma_J^{-1}y],
}
$$

就得到 $\sup_{\mathcal O_t}|Z_t(\mathcal O_t)-R(Y_I)|\to0$。这里右边虽是 Gaussian 型二次密度，但它作用于离散块配置上的真实中心缩放变量，绝非把离散配置律直接等同于连续 Gaussian 律。

令 $\mathbb P_I$ 为原 Gibbs 观察配置的产品概率。定义新概率 $\widehat{\mathbb P}_{I,t}$ 由密度 $R(Y_I)/\mathbb E_I R(Y_I)$ 给出。由于 $R>0$ 且有界，并且实际密度 $Z_t$ 的期望为1，统一逼近给 $\mathbb E_I R(Y_I)\to1$。归一化以后同样在配置空间上的 $L^1$ 密度误差趋0，故

$$
\boxed{\|\mathcal L(\mathcal O_t\mid E_t)-\widehat{\mathbb P}_{I,t}\|_{\rm TV}\to0 .}
$$

这是整个有限主体区间内所有占据变量的概率近似，测试可以依赖全部配置并随 $t$ 变化。与上一章小方差观测等价不同，此处不能去掉显式的 Gaussian 权重；它编码两个精确宏观整数约束传递给这一大块的限制。

## 146.3 条件块向量的 Gaussian 极限及矩阵计算

由原概率 $Y_I\to G_I\sim\mathcal N(0,\Sigma_I)$，结合第2节密度公式，对任意有界连续测试函数 $\phi:\mathbb R^2\to\mathbb R$ 有

$$
\mathbb E[\phi(Y_I)\mid E_t]\to
\int_{\mathbb R^2}\phi(y)R(y)g_{\Sigma_I}(y)dy .
$$

右边是真正归一化的中心 Gaussian 密度，因为 $\int g_{\Sigma_I}(y)g_{\Sigma_J}(-y)dy=g_\Sigma(0)$，即独立 Gaussian 和的卷积在0处的密度。直接乘指数，得到条件协方差

$$
\boxed{\Sigma_{I\mid E}=(\Sigma_I^{-1}+\Sigma_J^{-1})^{-1},\qquad
Y_I\mid E_t\xrightarrow{\ d\ }\mathcal N(0,\Sigma_{I\mid E}).}
$$

这一矩阵也可以写成

$$
\Sigma_{I\mid E}=\Sigma_I-\Sigma_I(\Sigma_I+\Sigma_J)^{-1}\Sigma_I
=\Sigma_I\Sigma^{-1}\Sigma_J .
$$

最后一式看似不对称，但等于对称的前式。为验证前式，记 $A=\Sigma_I,B=\Sigma_J$。$A-A(A+B)^{-1}A=A(A+B)^{-1}B$；对该矩阵右乘 $(A^{-1}+B^{-1})$，按顺序计算 $A(A+B)^{-1}B(A^{-1}+B^{-1})=A(A+B)^{-1}(B+A)A^{-1}=I$，故确为所求逆。该式也说明不需假定两个协方差矩阵可同时对角化。因为 $\Sigma_I\Sigma^{-1}\Sigma_I$ 严格正定，条件协方差在 Loewner 顺序下严格小于原区域的协方差；全区域约束减少了两个方向的波动。

此外在 $E_t$ 下，$Y_I+Y_J=c_t\to0$ 是精确关系。因此由联合连续映射，

$$
(Y_I,Y_J)\mid E_t\ \xrightarrow{\ d\ }\ (G,-G),\qquad
G\sim\mathcal N(0,\Sigma_{I\mid E}).
$$

若两个块分别在未条件概率下独立，在条件概率下它们的约束向量几乎由对方确定。这个联合分布在四维空间是退化的，但观察块本身的二维协方差仍严格正定。

## 146.4 条件与原产品律的非消失总变差距离

第2节的统一密度误差还允许计算原产品律与条件律的距离极限，而非仅给下界。因为

$$
\left|\mathbb E_I|Z_t-1|-\mathbb E_I|R(Y_I)-1|\right|
\le\mathbb E_I|Z_t-R(Y_I)|\to0,
$$

且 $|R(y)-1|$ 连续有界，原弱极限给

$$
\boxed{\lim_{t\downarrow0}
\|\mathcal L(\mathcal O_t\mid E_t)-\mathcal L(\mathcal O_t)\|_{\rm TV}
=\frac12\mathbb E_{G_I}|R(G_I)-1|.}
$$

这个常数严格大于0：因为 $\Sigma_I,\Sigma_J$ 均正定，$G_I$ 在全平面有严格正的密度；$R(y)$ 随正定二次型非恒定变化，在 $y=0$ 附近 $R(0)=\sqrt{\det(\Sigma_I+\Sigma_J)/\det\Sigma_J}>1$，在远处趋0。故 $|R(G_I)-1|$ 不会几乎必为0。另一方面该距离严格小于1，因为 $\mathbb E R(G_I)=1$ 且密度处处严格正，从

$$
\frac12\mathbb E|R(G_I)-1|=1-\mathbb E\min(R(G_I),1)
$$

即可看出。因此对于任意固定非零长度主体区间，精确约束的影响在整个块的总变差尺度并不消失，即使其中任意固定几个格点仍具有上一章的产品律极限。

作为进一步核对，可在白化变量中理解该常数对协方差的依赖。令 $Z=\Sigma_I^{-1/2}G_I$ 为标准二维 Gaussian，则 $R(G_I)=\sqrt{\det(I+H)}e^{-Z^THZ/2}$，其中 $H=\Sigma_I^{1/2}\Sigma_J^{-1}\Sigma_I^{1/2}\succ0$。正交对角化后，该距离只依赖 $H$ 的两个正本征值。若观察区缩短使 $\Sigma_I\to0$ 且 $\Sigma_J\to\Sigma$，则 $H\to0$，密度权趋1并有局部统一上界，故总变差极限常数趋0；这与第145章稀疏观察的机制相容。

## 146.5 方差及交叉协方差的矩收敛

分布收敛本身尚不足以得到协方差收敛。对固定观察区，令任意线性方向 $v\in\mathbb R^2$，$v^TY_I$ 为独立中心化和，其单项为 $\sqrt t v^Te(tj)(\xi_j-p_b(tj))$。在固定温度区间 $e(tj)$ 有界，方差和 $O(1)$，四阶矩和 $O(t)$，故四次展开给原概率下 $\mathbb E|v^TY_I|^4=O(1)$。由第2节的条件密度一致有界，条件四阶矩亦一致有界。这对两个坐标分别使用即可推出 $\mathbb E[\|Y_I\|^4\mid E_t]=O(1)$。因此各坐标均值、平方及交叉乘积一致可积，由第3节弱极限得到

$$
\begin{aligned}
&\mathbb E[Y_I\mid E_t]\to0,\qquad
\operatorname{Cov}(Y_I\mid E_t)\to\Sigma_{I\mid E},\\
&\operatorname{Cov}(Y_J\mid E_t)\to\Sigma_{I\mid E},\qquad
\operatorname{Cov}(Y_I,Y_J\mid E_t)\to-\Sigma_{I\mid E}.
\end{aligned}
$$

后两式更可由精确关系 $Y_J=c_t-Y_I$ 直接得到，所以无需再对无限补集重复四阶矩估计。此处交叉协方差矩阵定义为左向量中心列乘右向量中心行的期望。由这些式子可以定量读取固定部件数和能量如何在两个大块之间引入负相关矩阵；它与每个有限格点的渐近独立并不矛盾。

## 习题

<div data-mb-exercise="ch146-ex01">

证明固定温度区间及补集协方差矩阵正定，验证其各自中心极限和补集局部极限所需的保留块。

</div>

<div data-mb-exercise="ch146-ex02">

推导整个观察配置的 Gaussian 型渐近密度，并证明它与显式归一化重权产品律的总变差趋零。

</div>

<div data-mb-exercise="ch146-ex03">

计算条件中心块向量的 Gaussian 极限及三种协方差矩阵表达，证明观察块与补集的联合退化极限。

</div>

<div data-mb-exercise="ch146-ex04">

求原观察产品律和条件律之间的总变差距离极限，证明它严格介于0和1之间，并描述白化形式。

</div>

<div data-mb-exercise="ch146-ex05">

证明观察块条件四阶矩一致有界，从联合弱极限得到均值、方差及两区域交叉协方差的收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十六章)
