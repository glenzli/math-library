# 第三十五章　不同速度方向耦合之后，怎样找出最慢的熵收缩方向

上一章的速度 OU 方程在每个坐标上使用相同的摩擦率，Gaussian 转移核的线性部分就是标量 $e^{-t}$ 乘单位阵。若不同分量在随机扰动与线性漂移下耦合，最慢熵收缩一般不能直接由漂移矩阵的本征值读出。一个自然的有限维模型是保持标准 Gaussian 的线性随机通道。本章证明其相对熵收缩的**精确**系数由最大奇异值决定，再解释欠阻尼的两变量 OU 模型中，退化噪声为什么仍能在正时间产生严格收缩，却没有初刻的正统一指数斜率。

## 35.1　保持 Gaussian 的线性随机通道

所有向量取列向量。设 $C$ 为实 $d\times d$ 矩阵，Euclidean 算子范数 $\|C\|_{\rm op}\le1$。定义从输入概率法到输出概率法的通道 $K_C$：
$$
 Y=CX+\bigl(I_d-CC^{\mathsf T}\bigr)^{1/2}Z,\qquad
 Z\sim\gamma_d,\quad Z\perp X .
 \tag{35.1}
$$
这里矩阵平方根取对称半正定根；允许噪声协方差奇异。若 $X\sim\gamma_d$，输出是中心 Gaussian，协方差 $CC^{\mathsf T}+I_d-CC^{\mathsf T}=I_d$，故通道保持 $\gamma_d$。

对任意输入 $\mu\ll\gamma_d$，输出也绝对连续于 $\gamma_d$：以 $X\sim\gamma_d$ 的平稳联合概率为参考，将输入密度 $f(X)$ 作为联合概率的 Radon–Nikodym 导数，那么输出对 $\gamma_d$ 的密度就是条件期望 $\mathbb E[f(X)\mid Y]$。条件 Jensen 对 $x\log x$ 给
$$
 D(K_C\mu\mid\gamma_d)\le D(\mu\mid\gamma_d),
 \tag{35.2}
$$
其中 $D(\mu\mid\gamma_d)=\int f\log f\,d\gamma_d$。这种数据处理不等式由凸性得出，不需要矩阵 $C$ 可逆或噪声满秩。

若先用 $K_A$ 再用 $K_B$（各次噪声独立），条件均值是 $BA X$，累计噪声协方差为
$B(I_d-AA^{\mathsf T})B^{\mathsf T}+(I_d-BB^{\mathsf T})=I_d-BA(BA)^{\mathsf T}$，所以
$$
 K_B K_A=K_{BA}.
 \tag{35.3}
$$
该等式是输出概率法相等，不是要求可以使用同一个噪声变量实现路径逐点相等。

## 35.2　最大奇异值给出的尖锐熵系数

**定理 35.1（Gaussian 通道的尖锐相对熵收缩）。** 设 $C$ 满足上节条件。对任意 $\mu\ll\gamma_d$ 及有限相对熵，
$$
 D(K_C\mu\mid\gamma_d)\le\|C\|_{\rm op}^2 D(\mu\mid\gamma_d).
 \tag{35.4}
$$
且右侧乘法系数是对这些输入统一成立的最小常数。

**证明。** 记 $r=\|C\|_{\rm op}$。若 $r=0$，输出恒为 $\gamma_d$，结论成立。若 $0<r<1$，按 (35.3) 分解 $K_C=K_{C/r}K_{rI_d}$。后一通道是上一章时间 $-\log r$ 的 OU 转移，故由 (34.7) 将熵至多变成 $r^2$ 倍；再应用 (35.2) 得 (35.4)。若 $r=1$，直接用 (35.2)。因此上下端点也包含在同一结论中。

取输入 $\mu=N(m,I_d)$。由 (35.1) 得输出 $N(Cm,I_d)$，输入与输出熵分别为 $|m|^2/2$、$|Cm|^2/2$。取非零 $m$ 沿 $C^{\mathsf T}C$ 最大本征值对应的单位特征向量，熵比即为 $r^2$，证明尖锐性。证毕。

例如 $C=\operatorname{diag}(r_1,\ldots,r_d)$，各方向的衰减可不同，但允许任意初态时最坏熵比就是 $\max_j r_j^2$。对于非对称 $C$，将本征值模平方代入 (35.4) 一般不对；决定最坏平移 Gaussian 的是右最大奇异向量，而未必是本征向量。

## 35.3　非对称漂移 OU 与正时间的收缩

设 $B$ 是实 $d\times d$ 矩阵，$S=(B+B^{\mathsf T})/2$ 半正定。考虑
$$
 dV_t=-BV_tdt+\sqrt{2S}\,dW_t.
 \tag{35.5}
$$
积分线性方程得 $V_t=C_tV_0+Z_t$，$C_t=e^{-tB}$，其中独立中心 Gaussian 噪声 $Z_t$ 的协方差为
$$
 Q_t=\int_0^t e^{-sB}(2S)e^{-sB^{\mathsf T}}\,ds
     =I_d-C_tC_t^{\mathsf T}.
 \tag{35.6}
$$
最后一步对 $C_s C_s^{\mathsf T}$ 求导，利用 $B$ 与 $C_s$、$B^{\mathsf T}$ 与 $C_s^{\mathsf T}$ 分别交换。$Q_t$ 半正定，故 $\|C_t\|_{\rm op}\le1$，转移即 $K_{C_t}$，从而标准 Gaussian 是不变分布。

**定理 35.2（退化漂移扩散的统一熵系数）。** 对 (35.5)，每个 $t\ge0$ 最小的统一相对熵倍率是
$$
 \eta(t)=\|e^{-tB}\|_{\rm op}^2.
 \tag{35.7}
$$
若唯一向量 $x$ 满足 $S^{1/2}B^j x=0$（$j=0,\ldots,d-1$）的是 $x=0$，则每个 $t>0$ 都有 $\eta(t)<1$。反之，若存在这样的非零向量，则每个 $t\ge0$ 都有 $\eta(t)=1$。

**证明。** (35.7) 由定理 35.1 和 (35.6)。对确定性向量，有
$$
 |C_t x|^2=|x|^2-2\int_0^t|S^{1/2}C_s x|^2ds .
 \tag{35.8}
$$
这是从 $\frac d{ds}|C_sx|^2=-2(C_sx)^{\mathsf T}S(C_sx)$ 积分。若某单位向量在 $t>0$ 达到无衰减，则被积连续非负函数处处为零，故 $S^{1/2}e^{-sB}x=0$ 对 $0\le s\le t$。在零处逐阶微分给 $S^{1/2}B^jx=0$。反过来，若 $0\le j\le d-1$ 的这些式子为零，由 Cayley–Hamilton 定理所有更高次也为零；展开指数级数便给 $S^{1/2}e^{-sB}x=0$ 对所有 $s$。单位球紧，算子范数最大值实际达到；结合上述等价性得两个断言。证毕。

若 $S\ge\lambda I_d$，则 (35.8) 对应的微分不等式给 $\eta(t)\le e^{-2\lambda t}$。但当 $S$ 仅半正定时，这个简单的估计只给常数 $1$；此时漂移里面的反对称部分把尚未耗散的方向逐渐转到已耗散方向，才能获得严格衰减。

## 35.4　两变量耦合模型的短时熵收缩

**例题 35.3。** 取
$$
 B=\begin{pmatrix}0&-a\\a&b\end{pmatrix},
 \quad S=\begin{pmatrix}0&0\\0&b\end{pmatrix},
 \qquad b>0,\ a\ne0.
$$
由定理 35.2 的判据，$S^{1/2}x=0$ 迫使 $x_2=0$；再由 $S^{1/2}Bx=0$ 迫使 $ax_1=0$，故正时间 $\eta(t)<1$。精确的短时阶可从 (35.8) 读出。定义
$$
 G_t=I_2-C_t^{\mathsf T}C_t
     =2b\int_0^t C_s^{\mathsf T}e_2 e_2^{\mathsf T}C_s\,ds
$$
（与 (35.6) 的 $Q_t$ 次序不同）。$e_2^{\mathsf T}C_s=(-as+O(s^2),\,1-bs+O(s^2))$，于是积分得到
$$
 (G_t)_{11}=\tfrac23ba^2t^3+O(t^4),\quad
 (G_t)_{12}=-bat^2+O(t^3),\quad
 (G_t)_{22}=2bt+O(t^2).
$$
因此 $\operatorname{tr}G_t=2bt+O(t^2)$，$\det G_t=\tfrac13 b^2a^2t^4+O(t^5)$。最大本征值为 $2bt+O(t^2)$：它至少为 $(G_t)_{22}$，又不超过迹。最小本征值为行列式除最大本征值，故
$$
 \lambda_{\min}(G_t)=\tfrac16ba^2t^3+O(t^4),\qquad
 \eta(t)=1-\tfrac16ba^2t^3+O(t^4),\quad t\downarrow0.
 \tag{35.9}
$$
即时没有直接摩擦的第一分量不是永远无耗散，而是统一熵收缩起效有时间滞后。式 (35.9) 还证明不存在 $c>0$ 使 $\eta(t)\le e^{-ct}$ 对所有 $t\ge0$ 成立，因为这样的指数在零时刻即有非零负斜率。允许前置常数后的长时指数界却是另外一个问题：本例通过 $\eta(t+s)\le\eta(t)\eta(s)$ 和任意固定 $t_0>0$ 时 $\eta(t_0)<1$，就可以得到带前置常数的长时指数收缩。这区分了短时与长时的“指数收敛”。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 若 $C$ 是正交矩阵，证明 (35.2) 实际为等式。若 $C=0$，验证熵恒归零。分别解释两种极端情形中的噪声协方差。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 取 $C=\begin{pmatrix}0&r\\0&0\end{pmatrix}$，$0<r<1$。计算其本征值及范数，求精确熵倍率，并给出一个达到该倍率的平移 Gaussian 初态。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 对 (35.5) 若 $B=\operatorname{diag}(b_1,\ldots,b_d)$、$b_j\ge0$，求 $\eta(t)$。说明何时能得到每个正时间严格收缩。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 对例题 35.3 的两变量模型，若选择固定单位初始均值方向 $e_1$，证明其平移 Gaussian 的熵比为 $1-\tfrac23ba^2t^3+O(t^4)$；说明它为何并不是短时统一最坏比的三阶项。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对定理 35.2 的严格收缩情形，任取 $t_0>0$，记 $\rho=\eta(t_0)\in(0,1)$。证明 $\eta(t)\le \rho^{-1}e^{(\log\rho)t/t_0}$ 对全部 $t\ge0$ 成立，比较它与 (35.9) 排除的无前置常数指数界。

</div>
