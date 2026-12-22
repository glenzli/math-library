# 第七章　检偏方向怎样决定 Stokes 重建的稳定性

用两条正交的线偏振通道、一个斜向通道、一个圆偏振通道，第三章已经能反推出四个 Stokes 数。但四个读数刚好够解，不等于小误差不会被放大。举例说，把第四个通道改得越来越像一个线检偏通道，它直到最后一刻还保留一点圆偏振信息，矩阵也仍然可逆；然而要从近乎相同的几行读数里分出圆分量，准确度已经很差了。下面用同一张矩阵量出“可辨认”和“辨认得稳”的差别。

## 7.1 给每个理想检偏方向一行方程

沿用第五章的厄米基 $B_0=I_2,B_1,B_2,B_3$ 与符号 $S_3=-2\operatorname{Im}J_{xy}$。把未归一化 Stokes 向量记为 $S=(S_0,\mathbf S)$，其中 $\mathbf S=(S_1,S_2,S_3)^{\mathsf T}$。对单位方向 $\mathbf n\in\mathbb R^3$，令
$$
P_{\mathbf n}=\tfrac12\left(I_2+\sum_{\ell=1}^3 n_\ell B_\ell\right).
$$
$B_\ell^2=I_2$，不同的 $B_\ell$ 反对易，故 $\sum_\ell n_\ell B_\ell$ 的平方为 $I_2$。于是 $P_{\mathbf n}$ 是迹为 $1$ 的厄米幂等矩阵，即某个单位 Jones 矢量 $a$ 张成方向上的正交投影。任意 $\mathbf n$ 都代表一个理想的纯偏振分析通道，而不必限于线检偏。用基的迹正交性算读数：
$$
I(\mathbf n)=\operatorname{tr}(P_{\mathbf n}J)=\tfrac12(S_0+\mathbf n^{\mathsf T}\mathbf S).
$$

设在统一增益、同一入射相干矩阵下读取 $m$ 个强度，分析方向是 $\mathbf n_1,\ldots,\mathbf n_m$。令 $A$ 的第 $i$ 行为 $(1,\mathbf n_i^{\mathsf T})/2$，读数列向量为 $y$，理想模型是 $y=AS$。因此可唯一重建当且仅当 $A$ 满列秩。比如只取赤道方向就没有 $S_3$ 那列；当一个非零向量在 $A$ 的核里时，即便限制 $S_0>\|\mathbf S\|_2$，从任一内点沿这个核方向取足够小的正负扰动，也仍能得到两种相同读数的合法状态。

实际数据用 $y=AS+\eta$ 表示。满秩时，普通最小二乘的解是 $\widehat S=(A^{\mathsf T}A)^{-1}A^{\mathsf T}y$。若 $\eta$ 均值为零、协方差为 $\sigma^2 I_m$，则
$$
\operatorname{Cov}(\widehat S)=\sigma^2(A^{\mathsf T}A)^{-1},
$$
因为线性作用于噪声后，协方差矩阵在左右各乘一次该线性映射的矩阵和转置。这个噪声模型不等同于光子计数噪声，也没有把仪器标定误差当作独立加性误差。无论噪声是否随机，最坏误差放大都由奇异值控制：重建误差范数至多 $\|\eta\|_2/\sigma_{\min}(A)$。下文的条件数 $\kappa_2(A)=\sigma_{\max}(A)/\sigma_{\min}(A)$ 比较最强与最弱方向的灵敏度。

## 7.2 怎样让三个偏振方向一样好读

**定理 7.1（理想投影框架的条件数界）。** 满列秩的 $A$ 满足 $\kappa_2(A)\ge\sqrt3$；等号成立当且仅当
$$
\sum_{i=1}^m\mathbf n_i=0,\qquad
\sum_{i=1}^m\mathbf n_i\mathbf n_i^{\mathsf T}=\frac m3 I_3. \tag{7.1}
$$

**证明。** 写 $D=\sum_i\mathbf n_i\mathbf n_i^{\mathsf T}$、$u=\sum_i\mathbf n_i$，则
$$
A^{\mathsf T}A=\tfrac14\begin{pmatrix}m&u^{\mathsf T}\\u&D\end{pmatrix}.
$$
在强度轴单位向量上取 Rayleigh 商，得 $\lambda_{\max}(A^{\mathsf T}A)\ge m/4$。在纯偏振的三维坐标子空间内，$D$ 的迹为 $\sum_i\|\mathbf n_i\|^2=m$，故在它的单位最小特征向量上取 Rayleigh 商，得到 $\lambda_{\min}(A^{\mathsf T}A)\le m/12$。二者之比至少为 $3$，开方就是所述界。

若取等号，两条界都必须取等。于是强度轴方向本身实现最大 Rayleigh 商，是最大特征值的特征向量，所以 $u=0$。又 $D$ 的最小特征值至少 $m/3$，迹是 $m$，三个特征值都只能等于 $m/3$，即 (7.1)。反之，(7.1) 将 Gram 矩阵化为 $\operatorname{diag}(m/4,m/12,m/12,m/12)$，因此取等。证毕。

把 $\mathbf n_i$ 取为 $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$ 除以 $\sqrt3$，正好是正四面体的四个顶点；也可用六个坐标轴方向 $\pm e_1,\pm e_2,\pm e_3$。两组都有零一阶和、二阶的各向同性。这个界并不保证给任意指定的通道数都能取等，五通道的情形见习题。与偏振测量架的原始研究可对照 [Foreman、Favaro 与 Aiello 的论文](https://arxiv.org/abs/1506.06625)。

取等号时，最小二乘可直接写成
$$
\widehat S_0=\frac2m\sum_i y_i,\qquad
\widehat{\mathbf S}=\frac6m\sum_i\mathbf n_i y_i. \tag{7.2}
$$
例如六个坐标轴分别成对读取 $(6,2),(3,5),(6,2)$，每对都先列正方向。三个强度差为 $(4,-2,4)$，三对强度和均为 $8$，所以得到 $(8,4,-2,4)$。等方差模型下，每个偏振分量的估计方差是强度分量的三倍；这与 (7.1) 说的“三个偏振方向彼此一样”不矛盾。下一章还要处理另一种问题：当有噪声的读数代入 (7.2)，重建结果可能落在合法 Stokes 锥的外面。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $\mathbf n=(0,\sqrt3/2,1/2)^{\mathsf T}$。直接写出 $P_{\mathbf n}$，给出一个单位 Jones 分析矢量使 $aa^\dagger=P_{\mathbf n}$，并写出相应强度。注意采用第三章的圆分量正负号。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 用六个坐标轴方向，成对读数为 $(6,2),(4,6),(7,1)$。计算最小二乘 Stokes 向量和残差平方和；若每个通道噪声方差均为 $\sigma^2$ 且互不相关，求四个重建量的协方差矩阵。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 单用线检偏时，任取多少个线检偏方向，都不能确定圆偏振分量。证明只要三个线检偏方向在 Poincaré 赤道上是三个不同的点，再增加一个正圆偏振分析，就一定得到满秩矩阵。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 证明四通道取到 $\sqrt3$ 当且仅当四个单位方向组成正四面体。提示：将四个方向排成 $4\times3$ 矩阵 $N$，看 $NN^{\mathsf T}$ 是哪个投影矩阵的倍数。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 证明五个单位检偏方向不能取到 $\sqrt3$。提示：若满足 (7.1)，把归一化的三列方向和常数方向放入 $\mathbb R^5$，考察余下一个单位向量的各坐标平方。

</div>
