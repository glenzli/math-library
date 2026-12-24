# 第二十四章　连续的正核为何能从对角线读出全部迹

对一个连续积分核，沿着正方形的对角线积分似乎是很自然的迹公式。然而积分算子真正的谱是在无限维函数空间里计算的，单凭核连续还不能说明它是迹类。若核具有正性，事情就变得精确：谱展开不仅在平方积分意义下收敛，还可以在整个正方形上一致收敛。于是对角线不再是一个难以控制的零测集，而能可靠地读取迹；各阶 Fredholm 行列式积分也会逐项对应于谱的不同阶乘积。

## 24.1 从算子正性回到每一组采样点

设 $K$ 是 $[0,1]^2$ 上连续的 Hermitian 核，即 $K(x,y)=\overline{K(y,x)}$。定义积分算子
$$
 (Tf)(x)=\int_0^1 K(x,y)f(y)\,dy,\qquad f\in L^2(0,1).
$$
它把 $L^2$ 映到连续函数：由 Cauchy–Schwarz 不等式与 $K$ 的一致连续性，可控制不同 $x$ 上的输出差。它也是紧算子；例如将正方形按网格切成小矩形，以其上常值核逼近 $K$，得到有限秩算子且算子范数误差不超过核的一致误差。Hermitian 性说明 $T$ 自伴。

称 $K$ 为正核，若对所有有限点集 $x_1,\ldots,x_n$ 与复数 $a_1,\ldots,a_n$，
$$
 \sum_{i,j=1}^n\overline{a_i}K(x_i,x_j)a_j\ge0 .
$$
这里“正”并不是核的取值处处非负，而是采样后得到半正定矩阵。

**引理 24.1（两种正性等价）。** 连续 Hermitian 核 $K$ 为正核，当且仅当对应算子 $T$ 为正算子（即 $\langle Tf,f\rangle\ge0$）。

**证明。** 若所有采样矩阵半正定，对连续 $f$ 构造积分二次型 $\int\int K(x,y)f(y)\overline{f(x)}\,dx\,dy$ 的网格 Riemann 和。这些和均为非负实数，因为采样系数可取函数值乘相应区间长度。故积分非负，再由连续函数在 $L^2$ 中稠密及算子有界性推广。

反过来，固定有限点集，在每个 $x_i$ 附近取一个非负平滑窗 $b_{i,\varepsilon}$，支撑在与 $[0,1]$ 的交集内，积分为一，支撑半径趋零（端点使用单侧窗）。令 $f_\varepsilon=\sum_i a_i b_{i,\varepsilon}$。$T$ 的正性给其二次型非负；而一致连续性使每项 $\int\int K(x,y)b_{i,\varepsilon}(x)b_{j,\varepsilon}(y)\,dx\,dy$ 趋于 $K(x_i,x_j)$。求和的极限就是所需的半正定检验。这一方向不需要对这些窗的 $L^2$ 范数统一求界。

对于正核，取两个点的半正定矩阵行列式，立即得到
$$
 K(x,x)\ge0,\qquad
 |K(x,y)|^2\le K(x,x)K(y,y).
$$

## 24.2 Mercer 展开：将无穷个谱坐标组成一张连续图

**定理 24.2（连续正核的 Mercer 定理）。** 若 $K$ 为连续正核，记 $T$ 的全部正本征值为 $(\lambda_j)$（按重数计），选对应正交归一的本征函数 $(\phi_j)$ 的连续代表，则
$$
 K(x,y)=\sum_j\lambda_j\phi_j(x)\overline{\phi_j(y)}
$$
在整个 $[0,1]^2$ 上绝对一致收敛。特别地，$T$ 是迹类，且
$$
 \operatorname{Tr}T=\sum_j \lambda_j=\int_0^1 K(x,x)\,dx .
$$
这是 Mercer 的连续正核展开在闭区间上的情形，历史来源见 [Mercer 1909 年原论文](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/11/Mercer-original-compressed_compressed.pdf)。

**证明。** $T$ 为正紧自伴算子，紧谱定理给非负的本征值展开。每个正本征值的本征函数可选 $\phi_j=\lambda_j^{-1}T\phi_j$ 的连续代表。记
$$
 K_N(x,y)=\sum_{j\le N}\lambda_j\phi_j(x)\overline{\phi_j(y)}.
$$
对应的剩余连续核 $K-K_N$ 仍为正核：其算子是正谱展开中留下的正项，故为正算子，再用引理 24.1。从其对角值非负得到
$$
 \sum_{j\le N}\lambda_j|\phi_j(x)|^2\le K(x,x).
$$
因此每个 $x$ 都定义出一个 $\ell^2$ 向量
$$
 v(x)=(\sqrt{\lambda_j}\phi_j(x))_{j\ge1}.
$$
对两个点 $x,y$，在剩余正核上以系数 $(1,-1)$ 作正性检验，得到
$$
 \sum_{j\le N}\lambda_j|\phi_j(x)-\phi_j(y)|^2
 \le K(x,x)+K(y,y)-2\operatorname{Re}K(x,y).
$$
取 $N\to\infty$，说明 $\|v(x)-v(y)\|_{\ell^2}^2$ 也受右侧控制。右侧随 $y\to x$ 趋零，故 $v:[0,1]\to\ell^2$ 连续，像集是紧集。

设 $P_N$ 为坐标空间中保留前 $N$ 项的正交投影。对每个 $v$，$(I-P_N)v\to0$，且这些尾投影的范数都不超过一；由紧像集的有限 $\varepsilon$ 网，可把这个逐点收敛升级为 $\sup_x\|(I-P_N)v(x)\|_{\ell^2}\to0$。于是 Cauchy–Schwarz 给
$$
 \sup_{x,y}\sum_{j>N}\lambda_j|\phi_j(x)\overline{\phi_j(y)}|
 \le \sup_x\|(I-P_N)v(x)\|_{\ell^2}^2\longrightarrow0 .
$$
这给出核级数绝对一致收敛。设和为 $\widetilde K$。该连续核对应的积分算子是前述有限秩算子的算子范数极限，而紧谱定理又给它们以 $T$ 为算子范数极限。故 $K-\widetilde K$ 对应零算子。取任意 $x,y$ 并用两只积分为一、分别靠近这两个点的窄窗作双线性配对，就知其值在每个点都为零。因此 $K=\widetilde K$，不是仅几乎处处相等。

对角级数的一致收敛现在允许逐项积分，因为每个 $\|\phi_j\|_2=1$，
$$
 \int_0^1 K(x,x)\,dx
   =\lim_{N\to\infty}\sum_{j\le N}\lambda_j<\infty .
$$
于是正算子 $T$ 的非零奇异值正是 $\lambda_j$，其和有限，故为迹类；并由正算子的迹公式得到最后的等式。若正谱只有有限项，证明同样成立，省略后的尾部为零。

## 24.3 谱乘积怎样变回多个核采样的行列式

取上面定理的正核 $T$。定义迹类行列式 $D(z)=\det_F(I+z T)$；对正紧算子，这可由有限谱截断的普通行列式取迹范数连续极限得到，亦即
$$
 D(z)=\prod_j(1+z\lambda_j).
$$
因 $\sum_j\lambda_j<\infty$，乘积在紧集上收敛且可展开为按元素个数求和。记 $\mathcal X_n=[0,1]^n$。

**定理 24.3（正核 Fredholm 积分级数）。** 约定零阶积分为一，整个复平面上有
$$
 D(z)=\sum_{n=0}^\infty\frac{z^n}{n!}
         \int_{\mathcal X_n}\det[K(x_i,x_j)]_{i,j=1}^n\,dx_1\cdots dx_n .
$$
级数在紧集上一致绝对收敛。

**证明。** 先对有限展开 $K_N$。若 $n\le N$，用 Cauchy–Binet 公式分解有限采样矩阵的行列式，
$$
 \det[K_N(x_i,x_j)]
 =\sum_{j_1<\cdots<j_n\le N}
   \lambda_{j_1}\cdots\lambda_{j_n}
        \left|\det[\phi_{j_\ell}(x_i)]_{i,\ell=1}^n\right|^2 .
$$
当 $n>N$，核矩阵秩至多 $N$，其行列式为零。现在展开某个所写的行列式模平方，得到两组置换的带符号和；按 $x_i$ 分别积分时，由正交归一性可知只有两组置换完全相同的项非零，每项为一，共有 $n!$ 项。因此除以 $n!$ 后的积分就是有限谱的 $n$ 阶基本对称和，恰为 $\prod_{j\le N}(1+z\lambda_j)$ 中 $z^n$ 的系数。

对固定 $n$，$K_N$ 一致收敛到 $K$，所以有限尺寸的采样行列式也一致收敛，其积分收敛到所需系数。另一方面，正核的采样矩阵半正定，Hadamard 行列式不等式给
$$
 0\le \det[K(x_i,x_j)]\le\prod_{i=1}^n K(x_i,x_i) .
$$
对 $K_N$ 也成立，且 $K_N(x,x)\le K(x,x)$。故所有这些级数的尾部统一由 $\sum_{n>N_0}(|z|\operatorname{Tr}T)^n/n!$ 控制，保证紧集上一致收敛，并允许将有限谱公式取极限。原有限谱乘积也收敛到 $D(z)$，结论得证。

这里的连续正性负责核的精确对角读取，而行列式级数负责组合不同谱方向。下一章将不局限于正核，并用首余子式直接构造积分方程的预解核。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　一个正的秩一核。** 取 $K(x,y)=xy$，核对正性，求对应积分算子的唯一正本征值及归一化本征函数，并计算 $\operatorname{Tr}T$、$D(z)$。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　两个不正交的方向也能直接算。** 对 $K(x,y)=1+xy$，取 $a_1(x)=1,a_2(x)=x$。通过二阶 Gram 矩阵求 $D(z)$，并用对角核独立核对一次项系数。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　有限正交投影的组合系数。** 若 $\phi_1,\ldots,\phi_m$ 连续且在 $L^2(0,1)$ 中正交归一，取 $K=\sum_{j=1}^m\phi_j(x)\overline{\phi_j(y)}$，求所有阶的行列式积分除以 $n!$ 后的值。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　布朗协方差核与二阶边值问题。** 对 $K(x,y)=\min(x,y)$，证明其为正核，求所有正本征值，并从 Mercer 对角迹公式求其总和。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　仅检查对角尾部能否控制其余位置。** 对本章的 $K_N$，证明
$|K(x,y)-K_N(x,y)|\le\sqrt{(K(x,x)-K_N(x,x))(K(y,y)-K_N(y,y))}$，并给出由对角误差统一上界导出的算子范数误差。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
