# 第十四章　只知道低频表，怎样限制下一个谱隙

前几章常在固定体积或周长下寻找最优形状。若暂时不指定形状，只知道前几个 Dirichlet 振动频率，仍可以排除一个太大的下一阶谱隙。办法不是猜下一支振型长在哪里，而是把旧振型乘上一个坐标，看看新函数往高阶振型送出了多少。送出的总量可以从旧振型的梯度精确算出。

## 14.1 乘上一个函数，谱展开多出两张账

设 $\Omega\subset\mathbb R^d$ 是非空有界开集，以 $H_0^1(\Omega)$ 上的能量型 $\int_\Omega|\nabla v|^2$ 定义 Dirichlet Laplace 算子 $A=-\Delta_D$。其谱按重数排列为 $0<\lambda_1\le\lambda_2\le\cdots$，取实正交归一的振型 $u_i$。这里不要求边界光滑：将 $H_0^1(\Omega)$ 的函数零延拓到包围它的一个方盒中，Poincaré 不等式及紧的 $H_0^1\to L^2$ 嵌入给出正下界和紧预解算子。仍用第六、七章的弱方程解释 $Au_i=\lambda_i u_i$。

取一个实乘子 $g$，在区域附近光滑，且它及其一、二阶导数在区域内有界。记
$$
a_{ij}(g)=\langle gu_i,u_j\rangle_{L^2(\Omega)}.
$$
这些系数关于 $i,j$ 对称。我们要看的是差值 $\lambda_j-\lambda_i$ 对系数平方加的权，而不只是 $gu_i$ 的范数。

**引理 14.1（两条交换子和式）。** 对每个 $i$，
$$
\begin{aligned}
\sum_j(\lambda_j-\lambda_i)|a_{ij}(g)|^2&=\int_\Omega |\nabla g|^2 u_i^2,\\
\sum_j(\lambda_j-\lambda_i)^2|a_{ij}(g)|^2&=
\|2\nabla g\cdot\nabla u_i+(\Delta g)u_i\|_2^2 .
\end{aligned}
\tag{14.1}
$$

**证明。** $gu_i$ 和 $g^2u_i$ 都属于 $H_0^1(\Omega)$，因为有界光滑乘法延续了这一空间的紧支撑逼近。用 $g^2u_i$ 作弱方程的测试函数，再展开 $\nabla(gu_i)$，得到
$$
\|\nabla(gu_i)\|_2^2-\lambda_i\|gu_i\|_2^2=\int_\Omega|\nabla g|^2u_i^2 .
$$
左侧用能量型的谱分解和 Parseval 展开，就等于 (14.1) 的第一行。另一方面，在分布意义有
$$
(A-\lambda_i)(gu_i)=-2\nabla g\cdot\nabla u_i-(\Delta g)u_i .
$$
右侧在 $L^2$，所以 $gu_i$ 属于弱 Dirichlet 算子的定义域：先在紧支撑的光滑测试函数上验证，再按 $H_0^1$ 的稠密性延拓能量型关系。对此式作 $L^2$ 谱分解，系数正是 $(\lambda_j-\lambda_i)a_{ij}(g)$，得到第二行。第二行与 $\sum_j|a_{ij}(g)|^2<\infty$ 也确保第一行的级数绝对收敛。

对坐标 $g=x_\ell$，第一行右端恰为一，第二行是 $4\|\partial_\ell u_i\|_2^2$。坐标原点改变的只是乘子的常数部分，只影响 $a_{ii}$，因此两式都不在意把域放在何处。

## 14.2 低频之间互相交换的部分会抵消

**定理 14.2（Payne–Pólya–Weinberger 谱隙界）。** 对每个 $k\ge1$，
$$
\lambda_{k+1}-\lambda_k\le\frac{4}{dk}\sum_{i=1}^k\lambda_i .
\tag{14.2}
$$
连通性、边界形状和体积不进入右侧常数；本式不是给某一特定形状寻找最小的可能系数。经典原始工作见 [Payne、Pólya 与 Weinberger 的论文](https://doi.org/10.1002/sapm1956351289)。

**证明。** 固定坐标 $\ell$，把 (14.1) 的第一行对 $i\le k$ 求和。若 $j$ 也不超过 $k$，$(i,j)$ 和 $(j,i)$ 的项一正一负、平方权相等，故它们的和为零。因此
$$
k=\sum_{i\le k}\sum_{j>k}(\lambda_j-\lambda_i)|a_{ij}(x_\ell)|^2.
$$
设 $\delta=\lambda_{k+1}-\lambda_k\ge0$。在上述双重和中 $\lambda_j-\lambda_i\ge\delta$，故 $\delta$ 乘每项不大于把谱差改成平方后的项。于是
$$
k\delta\le4\sum_{i=1}^k\|\partial_\ell u_i\|_2^2.
\tag{14.3}
$$
这一步只丢掉了第二行中 $j\le k$ 的非负平方项。再对所有坐标求和，由 $\|\nabla u_i\|_2^2=\lambda_i$ 得 (14.2)。证明不需要谱隙非零；若前后落在同一个重根内，$\delta=0$，不等式仍成立。

**例题 14.3（长度怎么约掉）。** 在长 $L$ 的区间内，$\lambda_j=(\pi/L)^2j^2$。第一谱隙为 $3(\pi/L)^2$，(14.2) 的上界为 $4(\pi/L)^2$。一般的谱隙为 $(2k+1)(\pi/L)^2$，界为 $(2/3)(k+1)(2k+1)(\pi/L)^2$。从小域到大域，两边都只按 $L^{-2}$ 缩放；普适界不需要知道区间长度，但也并未给出每个样本的准确谱隙。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在一维区间 $(0,L)$ 取 $u_1=\sqrt{2/L}\sin(\pi x/L)$。令 $g=x$，计算 (14.1) 的两条和式。再将 $g$ 换成 $x-L/2$，用谱系数说明为什么和式保持不变。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在正方形 $(0,\pi)^2$ 上列出最前面的四个 Dirichlet 特征值（包括重数），用 (14.2) 分别检查 $k=2$ 和 $k=3$ 的谱隙。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 用 $g=v\cdot x$（$|v|=1$）证明 (14.3) 的方向版本。取矩形长边是短边的三倍，$k=1$，分别比较沿长边的上界、各向求和的 (14.2) 以及真实的第一谱隙。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 取两个相互不交的同长区间，每个长度为 $L$，写出前四个特征值。对 $k=1,2$ 分别检查 (14.2)，说明在重复特征值中间截断是否破坏证明。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 在习题 14.1 的区间和振型上取 $g=x^2$，直接算出 (14.1) 两个和式的值。可用 $\int_0^L x^2\cos(2\pi x/L)\,dx=L^3/(2\pi^2)$，但须说明二阶和式里哪一项来自 $\Delta g$。

</div>
