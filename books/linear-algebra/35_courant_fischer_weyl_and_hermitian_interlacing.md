# 第三十五章　不必逐一求特征向量，也能控制特征值的变化

实对称矩阵的最小与最大特征值可由 Rayleigh 商的极值刻画。本章将这一刻画推广至全部有序特征值，建立 Courant–Fischer 极小极大原理，进而证明压缩矩阵的 Poincaré 分离定理、矩阵和的 Weyl 不等式及低秩扰动的谱位置界。

## 35.1　从子空间上的极小极大找中间特征值

本章使用实欧氏空间 $\mathbb R^n$，$n\ge1$。对实对称矩阵 $A$，把其特征值（计代数重数）按非降次序排列为
$$
       \lambda_1(A)\le \cdots\le\lambda_n(A).
$$
仍用第七章的 Rayleigh 商 $R_A(x)=x^{\mathsf T}Ax/\|x\|^2$，其中 $x\ne0$。若 $L$ 是非零线性子空间，规定
$$
 m_A(L)=\min_{x\in L,\ \|x\|=1}x^{\mathsf T}Ax,\qquad
 M_A(L)=\max_{x\in L,\ \|x\|=1}x^{\mathsf T}Ax.
$$
子空间的单位球面紧且非空，因此两个极值都存在。以下极值的子空间不限于坐标子空间。

**定理 35.1（Courant–Fischer 极值刻画）。** 对 $1\le k\le n$，有
$$
 \begin{aligned}
 \lambda_k(A)&=\min_{\dim L=k}M_A(L),\\
 \lambda_k(A)&=\max_{\dim L=n-k+1}m_A(L).
 \end{aligned}
 \tag{35.1}
$$

**证明。** 取实标准正交特征基 $(e_i)_{i=1}^n$，特征值为 $\lambda_i(A)$。令 $H_k=\operatorname{span}(e_k,\ldots,e_n)$，维数为 $n-k+1$。对任意 $k$ 维子空间 $L$，因
$$
   \dim(L\cap H_k)\ge \dim L+\dim H_k-n=1,
$$
可取属于交集的单位向量 $x$。将 $x$ 写为 $e_k,\ldots,e_n$ 的线性组合，则 Rayleigh 商为相应特征值以坐标平方为权的加权和，故 $R_A(x)\ge\lambda_k(A)$。故每个 $L$ 的 $M_A(L)$ 至少为 $\lambda_k(A)$。取 $L=\operatorname{span}(e_1,\ldots,e_k)$，其中所有单位向量的商至多为 $\lambda_k(A)$，且在 $e_k$ 处取等。由此得到第一式及最优子空间的存在性。

对于第二式，令 $E_k=\operatorname{span}(e_1,\ldots,e_k)$。任何 $n-k+1$ 维子空间与 $E_k$ 的交空间非零，因此其最小值不超过 $\lambda_k(A)$。取子空间 $H_k$ 时，该空间上的单位向量的 Rayleigh 商均不小于 $\lambda_k(A)$，且在 $e_k$ 处取等。这证明第二式。

因此 (35.1) 的两类最优子空间的存在性不依赖 Grassmann 流形的紧性；谱定理已经给出了使其达到极值的具体子空间。当某个特征值有重数时，上述两式对任一标准正交特征基均成立。

**例 35.2（避开最陡方向）。** 对 $A=\operatorname{diag}(-2,1,7)$，中间特征值为 $1$。任意二维子空间均与 $\operatorname{span}(e_2,e_3)$ 有非零交空间，故该子空间的最大 Rayleigh 商不小于 $1$。而平面 $\operatorname{span}(e_1,e_2)$ 达到该界。反过来，每个二维平面的最小商至多为 $1$，而 $\operatorname{span}(e_2,e_3)$ 达到此界。候选空间不要求为坐标平面，具体坐标子空间仅用于实现等号。

## 35.2　压缩到任意子空间时的交错谱

设 $U\subset\mathbb R^n$ 是维数 $m$ 的子空间，$1\le m\le n$。用 $P_U$ 表示正交投影，定义 $A$ 在 $U$ 上的压缩为线性映射 $A_U:U\to U$，
$$
     A_U x=P_U Ax .
$$
它是实自伴算子，因为对 $x,y\in U$ 有 $\langle A_Ux,y\rangle=\langle x,A_Uy\rangle$。如果 $Q$ 是列为 $U$ 的标准正交基的 $n\times m$ 矩阵，那么 $A_U$ 在这组基下的矩阵为 $Q^{\mathsf T}AQ$。特别地 $Q$ 可以是矩形矩阵，压缩一般也不是相似变换；只有当 $U$ 为不变子空间时，压缩才等于 $A$ 在 $U$ 上的限制。

**定理 35.3（Poincaré 分离）。** 令 $r=n-m$，并将压缩矩阵的 $m$ 个特征值排列为 $\mu_1\le\cdots\le\mu_m$。则
$$
       \lambda_i(A)\le\mu_i\le\lambda_{i+r}(A),
              \qquad 1\le i\le m .
 \tag{35.2}
$$

**证明。** 对单位向量 $x\in U$，有 $\langle x,A_Ux\rangle=\langle x,Ax\rangle$，故压缩对应的 Rayleigh 商与原商在 $U$ 上一致。在 (35.1) 第一式中，将 $i$ 维子空间限制为 $U$ 的子空间，只可能增大所得最小值，因而 $\mu_i\ge\lambda_i(A)$。在第二式中，压缩算子的极大极小式所用子空间的维数为 $m-i+1=n-(i+r)+1$。原空间中同维数的子空间集合包含上述所有候选，故原矩阵的对应值 $\lambda_{i+r}(A)$ 不小于 $\mu_i$。综合两侧不等式即得结论。

当 $m=n-1$ 时，这就是 Cauchy 交错不等式
$$
       \lambda_1\le\mu_1\le\lambda_2\le\mu_2
       \le\cdots\le\mu_{n-1}\le\lambda_n .
$$
删除原矩阵某一行与同编号列得到的主子矩阵，是对应坐标超平面的压缩。因此该交错结论不仅适用于主子矩阵，也适用于任意超平面。若 $m=1$，即 Rayleigh 商的下界与上界分别为最小与最大特征值。

**例 35.4（压缩不会保留每条特征方向）。** 对 $A=\operatorname{diag}(0,2,5)$，取 $U=\operatorname{span}((e_1+e_3)/\sqrt2,e_2)$。在这组标准正交基下，压缩矩阵是 $\operatorname{diag}(5/2,2)$，所以其有序特征值为 $2,5/2$，满足 $0\le2\le2$ 和 $2\le5/2\le5$。然而 $A(e_1+e_3)=5e_3\notin U$，故该压缩算子并非原算子在不变子空间上的限制。

## 35.3　两个矩阵相加：Weyl 的有指标上下界

两个实对称矩阵的各自特征值一般不足以确定矩阵和的完整谱，但可以给出有序特征值的上下界。

**定理 35.5（Weyl 特征值和不等式）。** 若 $A,B$ 是同阶实对称矩阵，那么对 $1\le i,j\le n$，有
$$
 \begin{aligned}
  \lambda_{i+j-1}(A+B)&\ge \lambda_i(A)+\lambda_j(B),
       &&i+j-1\le n,\\
  \lambda_{i+j-n}(A+B)&\le \lambda_i(A)+\lambda_j(B),
       &&i+j-n\ge1 .
 \end{aligned}
 \tag{35.3}
$$

**证明。** 令 $A$ 的高特征值对应的子空间为由编号 $i,\ldots,n$ 的特征向量张成的空间，$B$ 的高特征值对应的子空间同理从编号 $j$ 开始。二者维数分别为 $n-i+1,n-j+1$，交集维数至少为 $n-i-j+2$。在第一式的指标条件下该下界为正；从交集中选取该维数的子空间 $L$。其中每个单位向量 $x$ 满足
$$
   R_{A+B}(x)=R_A(x)+R_B(x)
        \ge \lambda_i(A)+\lambda_j(B).
$$
由于 $\dim L=n-(i+j-1)+1$，(35.1) 的第二式给出第一条不等式。

再考察低特征值对应的子空间，分别由 $A$ 的前 $i$ 个、$B$ 的前 $j$ 个特征向量张成。交集维数至少为 $i+j-n$。在第二式的指标条件下，从其交空间选取该维数的子空间，每个单位向量的两个 Rayleigh 商之和不超过 $\lambda_i(A)+\lambda_j(B)$，应用 (35.1) 的第一式即得上界。

取 $j=1$ 得下界，取 $j=n$ 得上界。于是对每个 $k$，
$$
 \lambda_k(A)+\lambda_1(B)\le\lambda_k(A+B)
      \le\lambda_k(A)+\lambda_n(B).
 \tag{35.4}
$$
对实对称矩阵 $B$，欧氏算子范数 $\|B\|_2$ 等于特征值绝对值的最大值（在正交特征基中直接展开）。故 (35.4) 给出
$$
        |\lambda_k(A+B)-\lambda_k(A)|\le\|B\|_2 .
$$
上述估计针对同一排序指标的特征值，不要求对应的特征向量相同。

**例 35.6（指标界比统一界更细）。** 设 $n=3$，$A$ 的谱为 $(0,1,8)$，$B$ 的谱为 $(-3,2,4)$。按 (35.4)，$\lambda_2(A+B)\le5$。按 (35.3) 选择 $i=j=2$ 给出的是 $\lambda_1(A+B)\le3$ 和 $\lambda_3(A+B)\ge3$，并非直接关于中间特征值的不等式。若要进一步控制中间值，使用上界中 $i+j=5$、下界中 $i+j=3$，得
$$
 \max\{0+2,1-3\}\le\lambda_2(A+B)
       \le\min\{1+4,8+2\},
$$
即 $2\le\lambda_2(A+B)\le5$。与仅利用 $\lambda_1(B)$ 的 $-2$ 相比，下界提高至 $2$。

## 35.4　低秩修改控制能改变多少个谱位置

低秩对称扰动的算子范数可以很大，故 (35.4) 给出的统一范数界可能较粗。利用扰动核的维数可得到不依赖扰动范数的谱位置界。

**命题 35.7（秩扰动的谱位置界）。** 设 $E=E^{\mathsf T}$ 且 $\operatorname{rank}E\le r$，$0\le r\le n$。则
$$
 \begin{cases}
 \lambda_k(A+E)\le\lambda_{k+r}(A),&1\le k\le n-r,\\
 \lambda_k(A+E)\ge\lambda_{k-r}(A),&r+1\le k\le n .
 \end{cases}
 \tag{35.5}
$$
当 $E$ 半正定时，还有每个 $k$ 上的 $\lambda_k(A+E)\ge\lambda_k(A)$。

**证明。** 核 $N=\ker E$ 维数至少为 $n-r$，其上的两个矩阵二次型取值相同。若 $k+r\le n$，由 $A$ 的前 $k+r$ 个特征向量张成的空间与 $N$ 的交集至少 $k$ 维。取其中一个 $k$ 维子空间，对所有单位向量的 $A+E$ 商至多为 $\lambda_{k+r}(A)$，用 (35.1) 第一式得上界。若 $k-r\ge1$，由 $A$ 的第 $k-r$ 个至第 $n$ 个特征向量张成维数为 $n-k+r+1$ 的空间，与 $N$ 交集至少为 $n-k+1$ 维。选这个维数的子空间，全部单位向量的商至少为 $\lambda_{k-r}(A)$，用第二式得下界。最后 $E$ 为半正定时，在所有单位向量上 $R_{A+E}\ge R_A$，故用 (35.1) 任一式即得单调性。

例如 $A=\operatorname{diag}(1,2,3)$、$E=\operatorname{diag}(9,0,0)$ 时，新谱为 $(2,3,10)$。即使 $\|E\|_2=9$ 很大，秩一半正定扰动仍保证前两个新特征值分别位于原谱对应相邻项的闭区间内，这里两个上界都恰取等号。最后一个特征值则没有原谱位置上界，本例中其值为十。

上述不等式通过 Rayleigh 商的变分性质将二次型估计转化为有序谱的估计。下一章研究给定目标谱时，压缩谱的交错条件是否也是充分条件。

## 35.5　习题

<div data-mb-exercise="ch35-ex01">

**35.1** 设 $A=\operatorname{diag}(-3,-1,4,8)$。用维数交集论证任意二维子空间的最小商不超过 $4$，并找出达到 $4$ 的二维子空间。不要预先假定候选子空间由坐标轴张成。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2** 设 $A=\operatorname{diag}(0,2,4,8)$，取 $U=\operatorname{span}((e_1+e_4)/\sqrt2,(e_2+e_3)/\sqrt2)$。求压缩矩阵及其有序谱，核对 (35.2)，并判断 $U$ 是否为 $A$ 的不变子空间。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3** 设两实对称三阶矩阵的谱分别为 $(0,3,9)$、$(-5,2,7)$。仅用 (35.3) 的各个可用指标，分别给出和矩阵中间特征值的最强上界与最强下界。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4** 若 $A$ 为实对称矩阵且 $B-A$ 半正定，证明每个有序特征值满足 $\lambda_k(B)\ge\lambda_k(A)$。若此外 $B-A$ 正定，证明所有这些不等式严格成立。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5** 设 $A=\operatorname{diag}(0,1,2,3)$，$E=\operatorname{diag}(M,0,0,0)$，$M>3$。列出新谱并验证秩一半正定修改的相邻特征值界。说明为何不能要求最后一个新特征值也不超过原谱最大值。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
