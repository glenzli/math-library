# 第三十二章　有限 CMV 矩阵如何精确终止，怎样从局部酉块验证离散相位谱的稳定性

上一章在无限支持的单位圆测度上，将乘以 $z$ 的酉算子表示为交替二阶块对角矩阵的乘积。如果只给有限阶正定矩，第二十七章证明可通过一个自由边界相位生成全部最少原子表示。本章把该有限酉补全精确写成同形的 CMV 分解，只需在最后一块使用标量边界相位，而不是把无限矩阵裁剪。随后在有限正定矩的范围内证明：局部块的扰动上界可直接推出相位节点集合及有限阶读数的稳定性证书。

## 32.1　有限正定矩的边界参数

给定至阶 $n$ 的相位矩 $c_0=1,c_1,\ldots,c_n$，Toeplitz 矩阵正定。在第二十五章的反射递推中，这对应已知的参数
$$
 |\rho_0|,\ldots,|\rho_{n-1}|<1 .
$$
其中 $n=0$ 时没有已知内部反射参数。选任意 $|\beta|=1$ 作为最后一个边界相位。第二十五章通过设置 $\rho_n=\beta$ 得到秩 $n+1$ 的边界扩张和唯一圆周原子测度 $\nu_\beta$，支持为 $n+1$ 个互异点，正好实现所有原来已知的矩。第二十七章证明它也是有限维酉补全对应的谱测度，其特征多项式为
$$
 Q_\beta(z)=zP_n(z)-\beta p_n(z).
 \tag{32.1}
$$
因此在 $L^2(\nu_\beta)$ 中，除了原有的正交标准化多项式 $\phi_j,\phi_j^*$（$0\le j\le n$）外，还具有边界等式
$$
 z\phi_n=\beta\phi_n^*
               \quad\text{在 }\operatorname{supp}\nu_\beta\text{ 上}.
 \tag{32.2}
$$
因为每个支持点是 $Q_\beta$ 的根。不能再定义新的正范数 $\phi_{n+1}$：边界多项式 $P_{n+1}=Q_\beta$ 的范数为零，除以其范数不合法。这正是有限分块需要最后一个标量的原因。

将上一章定义 (31.4) 限制至索引 $0,\ldots,n$。其正交归一性证明只用上述正定矩与前 $n$ 阶多项式，所以仍然适用。又 $L^2(\nu_\beta)$ 恰有维数 $n+1$，因此两套均为完整正交归一基。

## 32.2　根据奇偶放置最后标量块

记有限维块矩阵的索引为 $0,\ldots,n$。当索引对 $(j,j+1)$ 完全包含在这个范围内时，仍用上一章的
$$
 \Theta_j=\begin{pmatrix}\rho_j&q_j\\q_j&-\overline{\rho_j}\end{pmatrix},
       \qquad q_j=\sqrt{1-|\rho_j|^2}\quad(0\le j<n).
$$
规定 $\mathcal L_{n,\beta}$ 包含从索引零开始的偶数二阶块；若末索引 $n$ 是偶数，以标量 $\beta$ 作为最后独立块。$\mathcal M_{n,\beta}$ 从索引零开始先取标量一，余下使用奇数二阶块；若末索引 $n$ 是奇数，以标量 $\beta$ 作为最后独立块。对于 $n=0$，即 $\mathcal L_{0,\beta}=(\beta)$、$\mathcal M_{0,\beta}=(1)$。

**定理 32.1（有限 CMV 终止）。** 在 $\chi_0,\ldots,\chi_n$ 基下，乘以 $z$ 的有限酉矩阵恰为
$$
 \mathcal C_{n,\beta}=\mathcal L_{n,\beta}\mathcal M_{n,\beta}.
 \tag{32.3}
$$
其特征多项式为 (32.1)，首坐标向量的谱测度为 $\nu_\beta$。

**证明。** 除最后的块之外，上一章定理31.2的逐块关系直接适用。若 $n=2k$ 为偶数，由边界等式 (32.2) 乘 $z^{-k}$，得
$z\eta_n=z^{1-k}\phi_n=\beta z^{-k}\phi_n^*=\beta\chi_n$；
所以 $\mathcal L$ 的最后一块正应为标量 $\beta$。若 $n=2k+1$ 为奇数，则边界式乘 $z^{-k-1}$，得
$\chi_n=z^{-k}\phi_n=\beta z^{-k-1}\phi_n^*=\beta\eta_n$；
所以 $\mathcal M$ 的最后一块应为标量 $\beta$。$n=0$ 的首标量关系也由 (32.2) 直接给出。

于是 $z\eta=\mathcal L_{n,\beta}\chi$、$\chi=\mathcal M_{n,\beta}\eta$，按上一章的行、列矩阵转换及复对称因子转置关系，得到 (32.3)。全部块均酉，故它酉。更重要的是它精确表示 $L^2(\nu_\beta)$ 中的乘法算子，而非把原无限矩阵裁去行列的近似。该乘法算子在原支撑点上的标准取值表示是以所有 $n+1$ 个互异支持点为特征值的对角矩阵，故特征多项式正是 (32.1)；$\mathbf e_0$ 对应函数一，其在各支持节点的平方分量等于该节点权重，故谱测度就是 $\nu_\beta$。证毕。

若仅把无限 CMV 矩阵取左上 $(n+1)\times(n+1)$ 子块，最后一行列通常会失去与外部的耦合，从而不再酉。标量边界终止恰用单位模条件补回正确的酉性。

## 32.3　两个低阶矩阵的具体检查

当 $n=1$，有
$$
 \mathcal L_{1,\beta}=\Theta_0,\qquad
 \mathcal M_{1,\beta}=\operatorname{diag}(1,\beta),\qquad
 \mathcal C_{1,\beta}
   =\begin{pmatrix}
       \rho_0&q_0\beta\\q_0&-\overline{\rho_0}\beta
      \end{pmatrix}.
 \tag{32.4}
$$
它的迹为 $\rho_0-\overline{\rho_0}\beta$、行列式为 $-\beta$，所以
$$
 \det(zI-\mathcal C_{1,\beta})
   =z^2-(\rho_0-\overline{\rho_0}\beta)z-\beta
   =zP_1-\beta p_1
$$
与 (25.3) 相符。首坐标读数 $c_1=\rho_0$，与边界相位无关。

当 $n=2$，有
$$
 \mathcal L_{2,\beta}=\Theta_0\oplus\beta,\qquad
 \mathcal M_{2,\beta}=1\oplus\Theta_1.
$$
于是
$$
 \mathcal C_{2,\beta}=
 \begin{pmatrix}
 \rho_0&q_0\rho_1&q_0q_1\\
 q_0&-\overline{\rho_0}\rho_1&-\overline{\rho_0}q_1\\
 0&\beta q_1&-\beta\overline{\rho_1}
 \end{pmatrix}.
 \tag{32.5}
$$
矩阵幂的首坐标读数给 $c_1=\rho_0$ 和 $c_2=\rho_0^2+q_0^2\rho_1$，仍与边界无关。$n=2$ 的最后边界相位仅出现在最后一行，并不意味着任意高阶矩都与边界无关；定理保证的是至 $n$ 阶的原始矩复现。

## 32.4　相邻酉块的扰动控制

设对相同维数 $n+1$，另一组内部参数为 $\widetilde\rho_j$、边界参数为 $\widetilde\beta$，其中 $|\widetilde\rho_j|<1$、$|\widetilde\beta|=1$。令 $\widetilde q_j=\sqrt{1-|\widetilde\rho_j|^2}$。对二阶块，其差可分成对角部分和非对角部分，
$$
 \Theta_j-\widetilde\Theta_j=
 \begin{pmatrix}\rho_j-\widetilde\rho_j&0\\
                 0&-\overline{\rho_j-\widetilde\rho_j}\end{pmatrix}
 +\begin{pmatrix}0&q_j-\widetilde q_j\\q_j-\widetilde q_j&0\end{pmatrix}.
$$
因此算子范数满足
$$
 \|\Theta_j-\widetilde\Theta_j\|_2
 \le |\rho_j-\widetilde\rho_j|+|q_j-\widetilde q_j|
 \le |\rho_j-\widetilde\rho_j|
            +\sqrt{2|\rho_j-\widetilde\rho_j|}.
 \tag{32.6}
$$
最后一步由对非负 $a,b$ 有 $|\sqrt a-\sqrt b|\le\sqrt{|a-b|}$，且
$||\rho_j|^2-|\widetilde\rho_j|^2|\le2|\rho_j-\widetilde\rho_j|$。若两个参数的模均不超过固定 $r<1$，则由于平方根分母有正下界，还可用线性估计
$$
 |q_j-\widetilde q_j|
 =\frac{||\rho_j|^2-|\widetilde\rho_j|^2|}{q_j+\widetilde q_j}
 \le\frac{r}{\sqrt{1-r^2}}|\rho_j-\widetilde\rho_j|.
 \tag{32.7}
$$
在参数接近单位圆边界时，(32.7) 的常数可能增大；此时仍可使用 (32.6) 的统一平方根估计。

**定理 32.2（酉分解的误差界）。** 记
$\epsilon_L=\|\mathcal L_{n,\beta}-\widetilde{\mathcal L}_{n,\widetilde\beta}\|_2$、
$\epsilon_M=\|\mathcal M_{n,\beta}-\widetilde{\mathcal M}_{n,\widetilde\beta}\|_2$，则
$$
 \|\mathcal C_{n,\beta}-\widetilde{\mathcal C}_{n,\widetilde\beta}\|_2
                 \le\epsilon_L+\epsilon_M .
 \tag{32.8}
$$
每个因子的差仍是块对角矩阵，其范数恰为各块差范数最大值，可由 (32.6) 或 (32.7) 及末标量差 $|\beta-\widetilde\beta|$ 控制。

**证明。** 省略下标，直接拆成
$\mathcal L\mathcal M-\widetilde{\mathcal L}\widetilde{\mathcal M}
=(\mathcal L-\widetilde{\mathcal L})\mathcal M+
\widetilde{\mathcal L}(\mathcal M-\widetilde{\mathcal M})$。
两个未改变的乘子均为酉，范数一，三角不等式给 (32.8)。块对角算子的二次范数平方为各分块范数平方之和，因此上界为最大块范数；在某个最大块的单位向量上取到该范数，证明等价。证毕。

这个误差界不随块的数量直接线性累加，关键在于两层交错而各层内的块互相正交。不过它只是给定反射参数误差到矩阵误差的传递；若反射参数本身从带噪 Toeplitz 矩计算，还需另外认证前置矩阵正定及参数误差。

## 32.5　从酉矩阵误差得到谱节点和矩读数证书

**命题 32.3（有限正常谱的集合稳定性）。** 令 $C,\widetilde C$ 为两个有限维酉矩阵，若 $\|C-\widetilde C\|_2\le\epsilon$，则它们的特征值集合在复平面 Euclidean 距离下满足
$$
 d_H(\operatorname{spec}C,\operatorname{spec}\widetilde C)\le\epsilon.
 \tag{32.9}
$$

**证明。** 对任一 $C$ 的特征值 $\lambda$，取单位特征向量 $v$。由于 $(\widetilde C-\lambda I)v=(\widetilde C-C)v$，其范数至多 $\epsilon$。因 $\widetilde C$ 酉，可用正交归一本征基展开 $v=\sum_j a_jw_j$，对应特征值 $\widetilde\lambda_j$。于是
$$
 \|(\widetilde C-\lambda I)v\|_2^2
   =\sum_j|a_j|^2|\widetilde\lambda_j-\lambda|^2
   \ge \min_j|\widetilde\lambda_j-\lambda|^2
$$
（$\sum_j|a_j|^2=1$）。故每个原特征值到另一谱集合距离不超过 $\epsilon$。交换两个矩阵给反向距离界，得到 (32.9)。证毕。

该论证适用于有限正常矩阵；若仅是非正规矩阵，不能使用同样的正交谱展开。式 (32.9) 也只认证集合之间的距离，不自动给重数一一配对或每个谱权重的误差。最后还可比较首坐标矩读数：

**命题 32.4（矩的稳定性）。** 对 $k\in\mathbb Z$，
$$
 |\mathbf e_0^*C^k\mathbf e_0
              -\mathbf e_0^*\widetilde C^k\mathbf e_0|
                 \le |k|\epsilon.
 \tag{32.10}
$$
**证明。** 对于 $k\ge1$，由矩阵幂差望远镜恒等式
$$
 C^k-\widetilde C^k
 =\sum_{j=0}^{k-1}C^{k-1-j}(C-\widetilde C)\widetilde C^j
$$
得算子范数至多 $k\epsilon$，因为全部酉幂范数一；单位坐标向量读数差也因此满足相同界。负 $k$ 可取首坐标读数的共轭，因 $C^{-1}=C^*$ 等；零阶读数均为一。故得结论。证毕。

与 (32.8) 联用，有限维 CMV 参数变化既可控制离散谱节点集合，又可控制每个指定整数阶的频率矩读数。另一方面，若只改变末边界相位而保持内部参数相同，所有 $|k|\le n$ 的读数实际上完全不变（定理27.2）；(32.10) 仅是适用于更一般参数扰动的保守上界，不应代替已知的准确复现性质。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　两个节点的边界矩阵。** 取 $n=1,\rho_0=0,\beta=-1$。写 $\mathcal C_{1,\beta}$，求其特征值和首坐标谱权重，并验证 $c_1=0$。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　三节点均匀相位矩。** 取 $n=2,\rho_0=\rho_1=0,\beta=1$，写 (32.5) 的矩阵及特征多项式；求 $c_1,c_2,c_3$ 的首坐标读数。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　内点参数的线性界。** 若 $\rho,\widetilde\rho$ 的模均不超过 $3/5$ 且 $|\rho-\widetilde\rho|\le1/100$，用 (32.7) 给出 $|q-\widetilde q|$ 的上界，并由 (32.6) 第一不等式给块差范数上界。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　块误差传到节点和矩。** 若两有限 CMV 矩阵的偶、奇块因子差范数分别不超过 $1/100$ 与 $1/200$，给它们谱集合的 Hausdorff 距离上界及首坐标第五阶矩的差上界。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　只改变最后的边界相位。** 固定全部内部反射参数，将 $\beta$ 改为另一单位复数 $\widetilde\beta$。证明 (32.8) 给矩阵差范数上界 $|\beta-\widetilde\beta|$，并说明所复现的至 $n$ 阶矩实际上有怎样的变化。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
