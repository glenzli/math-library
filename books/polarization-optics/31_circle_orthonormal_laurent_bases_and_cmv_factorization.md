# 第三十一章　圆周正交多项式如何构造统一的五对角酉算子

第二十五章从相位矩推导首一正交多项式及其反转多项式的递推，第二十七章则说明有限矩可以通过乘以 $z$ 的酉补全得到离散表示。若相位测度有无限支持，乘以 $z$ 自然是整个 $L^2$ 空间上的一个酉算子；但若只用普通多项式作为基，它的矩阵一般不是固定带宽的。通过交替引入正、负次数的 Laurent 多项式，可以构造两套相互配合的正交归一基，并将乘法算子表示成两个相邻二阶酉块对角矩阵的乘积，即 CMV 矩阵。本章严格处理这一因子分解的符号、归一及矩阵转置约定。

## 31.1　标准化 Szegő 递推

令 $\nu$ 为单位圆 $\mathbb T$ 上具有无限支持的概率测度，内积采用前文约定
$$
 \langle f,g\rangle=\int_{\mathbb T}\overline f g\,d\nu ,
$$
即对第二变量线性。每个有限阶 Toeplitz 矩阵正定（否则某个非零多项式在无限支持上消失，不可能）。沿用第二十五章的 $P_n,p_n,\delta_n,\rho_n$，定义
$$
 \phi_n=P_n/\sqrt{\delta_n},\qquad
 \phi_n^*=p_n/\sqrt{\delta_n},\qquad
 q_n=\sqrt{1-|\rho_n|^2}>0 .
 \tag{31.1}
$$
其中 $\rho_n$ 是前文的复反射参数，$q_n$ 为其实正补量，不可混淆二者。由 (25.3) 的范数递推，
$$
 q_n\phi_{n+1}=z\phi_n-\rho_n\phi_n^*,
 \qquad
 q_n\phi_{n+1}^*=\phi_n^*-\overline{\rho_n}z\phi_n.
 \tag{31.2}
$$
在这个约定下，通常另一种记法的 Verblunsky 参数 $\alpha_n$ 满足 $\overline{\alpha_n}=\rho_n$；本书继续使用 $\rho_n$ 以保持与第二十五章一致。

重排第一式得 $z\phi_n=\rho_n\phi_n^*+q_n\phi_{n+1}$，把它代入第二式并除以 $q_n$，便得到
$$
 \begin{pmatrix}z\phi_n\\\phi_{n+1}^*\end{pmatrix}
    =\Theta_n\begin{pmatrix}\phi_n^*\\\phi_{n+1}\end{pmatrix},
 \qquad
 \Theta_n=\begin{pmatrix}\rho_n&q_n\\q_n&-\overline{\rho_n}\end{pmatrix}.
 \tag{31.3}
$$
矩阵 $\Theta_n$ 是复对称酉矩阵，因为两列长度均为一且内积为零；其行列式为 $-|\rho_n|^2-q_n^2=-1$。注意它一般不是 Hermitian 矩阵，所以使用转置和使用共轭转置是有差别的。

## 31.2　两套 Laurent 正交归一基

定义
$$
 \begin{array}{ll}
 \chi_{2k}=z^{-k}\phi_{2k}^*,&
 \chi_{2k+1}=z^{-k}\phi_{2k+1},\\[2pt]
 \eta_{2k}=z^{-k}\phi_{2k},&
 \eta_{2k+1}=z^{-k-1}\phi_{2k+1}^*,
 \end{array}
 \qquad k=0,1,\ldots .
 \tag{31.4}
$$

**引理 31.1（交替次数的标准正交化）。** $\chi_0,\chi_1,\ldots$ 是按 $1,z,z^{-1},z^2,z^{-2},\ldots$ 顺序作 Gram–Schmidt 得到的标准正交归一基（新次数的系数为正实数）；$\eta_0,\eta_1,\ldots$ 则对应顺序 $1,z^{-1},z,z^{-2},z^2,\ldots$。二者都为 $L^2(\nu)$ 的完整正交归一基。

**证明。** 先考察 $\chi$。$\chi_0=\phi_0^*=1$，范数为一。对 $k\ge1$，在第 $2k$ 步之前的 Laurent 空间为 $\operatorname{span}\{z^{-(k-1)},\ldots,z^k\}$，乘 $z^k$ 后变成 $\operatorname{span}\{z,\ldots,z^{2k}\}$。而 $\phi_{2k}^*$ 恰与这组正次数多项式正交（第二十五章），所以 $\chi_{2k}$ 与前面的空间正交。它的指数范围从 $-k$ 到 $k$，其中新出现的最小次数 $-k$ 的系数为 $\delta_{2k}^{-1/2}>0$，因此加上它正好扩张为含该新次数的空间。

对第 $2k+1$ 步，之前的指数范围为 $-k,\ldots,k$，乘 $z^k$ 后是 $0,\ldots,2k$ 次普通多项式；$\phi_{2k+1}$ 与其正交。$\chi_{2k+1}$ 的新最高指数为 $k+1$，系数正，故给下一步的标准正交化。因为 $|z|=1$，各个乘法移位保持范数一，证明整套 $\chi$。

对 $\eta$，第 $2k$ 步（$k\ge1$）之前的指数范围为 $-k,\ldots,k-1$，乘 $z^k$ 后为 $0,\ldots,2k-1$；$\phi_{2k}$ 与其正交，且新最高指数 $k$ 的系数正。第 $2k+1$ 步之前指数为 $-k,\ldots,k$，乘 $z^{k+1}$ 后为 $1,\ldots,2k+1$；$\phi^*_{2k+1}$ 与其正交，且新最小指数 $-k-1$ 的系数为正。因此 $\eta$ 也是标准正交化。两种序列的有限前缀并集都包含全部 Laurent 多项式；三角多项式在单位圆连续函数中一致稠密，而连续函数在有限 Borel 测度的 $L^2$ 中稠密，故二者都完整。证毕。

这一交替次序是矩阵能够稀疏化的关键。如果只沿 $1,z,z^2,\ldots$ 增加次数，不一定得到整个 $L^2$ 的完整正交基，也失去下一节的两个紧邻二阶关系。

## 31.3　两个块对角矩阵的精确关系

把两套函数按无限列记为 $\chi=(\chi_0,\chi_1,\ldots)^{\mathsf T}$ 和 $\eta=(\eta_0,\eta_1,\ldots)^{\mathsf T}$。这个记号只用于逐个分量的有限行关系，并不要求对某个圆周点全部取值构成 $\ell^2$ 向量。定义在 $\ell^2(\mathbb N_0)$ 上的两个块对角酉算子
$$
 \mathcal L=\Theta_0\oplus\Theta_2\oplus\Theta_4\oplus\cdots,
 \qquad
 \mathcal M=1\oplus\Theta_1\oplus\Theta_3\oplus\cdots .
 \tag{31.5}
$$
$\mathcal L$ 的二阶块位于索引对 $(0,1),(2,3),\ldots$；$\mathcal M$ 先在索引零取标量一，其他块位于 $(1,2),(3,4),\ldots$。因每个有限块酉，块直和保持所有分块平方范数且逆为相应酉块的逆直和，因此二者为 $\ell^2$ 上的酉算子。

**定理 31.2（两种基的块关系）。** 逐分量有
$$
 z\eta=\mathcal L\chi,\qquad
 \chi=\mathcal M\eta .
 \tag{31.6}
$$

**证明。** 对 (31.3) 取偶数 $n=2k$，乘 $z^{-k}$。左侧两项变为
$z^{1-k}\phi_{2k}=z\eta_{2k}$、
$z^{-k}\phi_{2k+1}^*=z\eta_{2k+1}$；
右侧向量是 $(\chi_{2k},\chi_{2k+1})^{\mathsf T}$，故给第一式的相应块。对于奇数 $n=2k+1$，把 (31.3) 乘 $z^{-k-1}$，左侧成为 $(\chi_{2k+1},\chi_{2k+2})^{\mathsf T}$，右侧的向量正是 $(\eta_{2k+1},\eta_{2k+2})^{\mathsf T}$。这给第二式的所有二阶块，另有 $\chi_0=\eta_0=1$ 给首标量块。证毕。

由于乘 $z$ 与固定矩阵系数可交换，(31.6) 进一步给
$$
 z\chi=\mathcal M\mathcal L\chi.
 \tag{31.7}
$$
必须注意，这只是把每个基函数乘 $z$ 表成基函数组合的**行形式**，还不是采用列坐标约定的算子矩阵。下一节明确完成此转换。

## 31.4　乘法算子的 CMV 矩阵

定义单位圆上的乘法算子 $(Uf)(z)=zf(z)$。它在 $L^2(\nu)$ 上为酉，因为 $|z|=1$，逆为乘 $z^{-1}$。在 $\chi$ 基下，采用标准列坐标矩阵
$$
 \mathcal C_{ij}=\langle\chi_i,U\chi_j\rangle.
$$

**定理 31.3（CMV 分解）。** 有
$$
 \mathcal C=\mathcal L\mathcal M .
 \tag{31.8}
$$
特别地矩阵为五对角带状矩阵，即 $\mathcal C_{ij}=0$ 当 $|i-j|>2$，而且它在 $\ell^2(\mathbb N_0)$ 上酉。

**证明。** (31.7) 的第 $j$ 行说明
$U\chi_j=\sum_i(\mathcal M\mathcal L)_{ji}\chi_i$。
由内积对第二变量线性，取与 $\chi_i$ 的内积，得
$\mathcal C_{ij}=(\mathcal M\mathcal L)_{ji}$。由于 $\Theta_n$ 复对称，$\mathcal L^{\mathsf T}=\mathcal L$、$\mathcal M^{\mathsf T}=\mathcal M$，所以逐元素转置得到 $\mathcal C=(\mathcal M\mathcal L)^{\mathsf T}=\mathcal L\mathcal M$。各块每一行列至多跨一个相邻索引，乘积至多跨两个，故带宽为五；又每个因子酉，其乘积酉。证毕。

例如写出矩阵最上方两行：
$$
 \begin{pmatrix}
 \rho_0&q_0\rho_1&q_0q_1&0&\cdots\\
 q_0&-\overline{\rho_0}\rho_1&-\overline{\rho_0}q_1&0&\cdots
 \end{pmatrix}.
$$
第一列给 $z=\rho_0\chi_0+q_0\chi_1$，恰与第一个标准化递推吻合。该乘积是由正交基的相邻块变化导出，而不是将一般矩阵人为截断为五对角的近似。

## 31.5　相位矩就是循环向量的矩阵读数

记 $\mathbf e_0,\mathbf e_1,\ldots$ 为 $\ell^2$ 标准坐标向量。因为 $\chi_0=1$，由 $\mathcal C$ 的酉等价定义，
$$
 c_k=\int_{\mathbb T}z^k\,d\nu(z)
              =\langle\mathbf e_0,\mathcal C^k\mathbf e_0\rangle
              \qquad(k\in\mathbb Z).
 \tag{31.9}
$$
负次幂使用酉逆 $\mathcal C^{-1}=\mathcal C^*$，所以 $c_{-k}=\overline{c_k}$。又 $\{U^k1:k\in\mathbb Z\}$ 是全部单项 Laurent 函数，线性张成在 $L^2(\nu)$ 中稠密。因此 $\mathbf e_0$ 对双侧酉幂是循环向量。这里需要双侧幂，不能不加条件地用仅有非负幂的多项式系统声称密度。

这是把相位测度与一串局部酉块精确对应的方法：所有矩由乘法算子的循环向量读数恢复，所有有限阶反射参数又能通过前文的 Toeplitz 递推恢复。下一章将从这个无限结构导出有限正定矩的终止矩阵，并给以块参数变动认证谱节点和矩读数变化的误差界。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　第一个标准化递推。** 设 $c_1=a$、$|a|<1$。求 $\rho_0,q_0,\phi_1,\phi_1^*$，并验证 (31.3) 在 $n=0$ 的两行等式。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　块的酉性。** 对任意复数 $\rho$ 满足 $|\rho|<1$，及 $q=\sqrt{1-|\rho|^2}$，直接计算 $\Theta^*\Theta$ 和 $\det\Theta$，说明 $\Theta$ 是复对称但一般非 Hermitian。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　均匀圆周的 Laurent 基。** 若 $\nu$ 为单位圆的均匀概率测度，证明 $\rho_n=0$、$\phi_n=z^n,\phi_n^*=1$，写出 $\chi$ 的前五个函数。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　均匀圆周矩阵的前两列。** 在上一题条件下，用乘以 $z$ 的定义求 $\mathcal C\mathbf e_0,\mathcal C\mathbf e_1$，再用块分解 (31.8) 复核相同结果。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　头两个相位矩。** 由 (31.8) 第一列以及第一行，推出 $c_1=\rho_0$、$c_2=\rho_0^2+q_0^2\rho_1$，并与可行矩圆盘的反射参数递推 (25.1) 比较。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
