# 第五十二章　Fredholm 行列式及其解析性质

Fredholm 行列式将有限矩阵的行列式推广至迹类算子的恒等扰动。借助外幂算子及其迹范数的阶乘上界，可构造绝对收敛的行列式级数。本章证明该行列式与有限维定义兼容、在迹范数下连续且满足乘法性，并给出有界可逆性的判据及局部解析表达。上述结论不依赖扰动算子的自伴性。

## 52.1 外幂算子及其迹范数

沿用上一章的可分复 Hilbert 空间与迹类记号。对 $k\ge1$，Hilbert 空间的第 $k$ 个外幂 $\bigwedge^k\mathcal H$ 可构造为 Hilbert 张量积 $\mathcal H^{\otimes k}$ 的反对称闭子空间。向量外积取归一化
$$
 v_1\wedge\cdots\wedge v_k
  =\frac1{\sqrt{k!}}\sum_{\pi\in S_k}\operatorname{sgn}(\pi)
             v_{\pi(1)}\otimes\cdots\otimes v_{\pi(k)} .
$$
若 $(v_j)$ 为一组正交归一基，则递增指标的外积构成外幂空间的正交归一基。对有界算子 $T$，$T^{\otimes k}$ 与张量因子的置换交换，因此使反对称子空间不变。其在该子空间上的限制记作 $\bigwedge^k T$，在简单外积上逐因子作用算子 $T$。

**命题 52.1（外幂的迹范数）。** 若 $T$ 为迹类，$s_j$ 为其奇异值，则
$$
 \left\|\bigwedge\nolimits^k T\right\|_1
   =\sum_{j_1<\cdots<j_k}s_{j_1}\cdots s_{j_k}
   \le\frac{\|T\|_1^k}{k!}.
$$

**证明。** 利用上一章的奇异向量表示 $T v_j=s_j u_j$ 逐因子计算外幂作用，得到
$$
 \bigwedge\nolimits^k T(v_{j_1}\wedge\cdots\wedge v_{j_k})
 =(s_{j_1}\cdots s_{j_k})
                  (u_{j_1}\wedge\cdots\wedge u_{j_k}).
$$
正奇异值对应的两组外积分别正交归一；若输入外积有属于 $\ker T$ 的因子，输出为零。将右奇异向量与核的一组正交归一基合并为全基，由此得到外幂的奇异值展开。仅保留原算子的前 $N$ 个正奇异方向产生有限秩外幂，其余每个非零乘积不超过 $s_{N+1}\|T\|^{k-1}$，因而在算子范数下的余项趋于零（当 $T=0$ 时显然成立）。故外幂紧，且其迹范数为所有乘积之和。对有限奇异值部分和作 $k$ 次幂展开，每个由互异指标构成的乘积出现 $k!$ 次，其余项非负；令截断指标趋于无穷即得所需阶乘上界。

## 52.2 行列式级数与连续性

对 $T\in\mathcal S_1$ 定义
$$
 D(T)=\det\nolimits_F(I+T):=
  \sum_{k=0}^\infty\operatorname{Tr}\bigl(\bigwedge\nolimits^k T\bigr),
$$
其中第零项约定为一。命题 52.1 与上一章的迹绝对值界给出
$$
 |D(T)|\le e^{\|T\|_1}.
$$
对每个 $z\in\mathbb C$，$D(zT)=\sum_{k\ge0}z^k\operatorname{Tr}(\bigwedge^k T)$，其幂级数由 $\|T\|_1^k/k!$ 控制，因而在全复平面上是整函数。特别地，
$$
 D(0)=1,\qquad
 D(hT)=1+h\operatorname{Tr}T+O(|h|^2)\quad(h\to0).
$$

**定理 52.2（有限维兼容与迹范数连续）。** 若 $T$ 有限秩，取足够大的有限维子空间 $E$ 使 $T=P_E T P_E$，则 $D(T)$ 等于有限矩阵 $I_E+T|_E$ 的普通行列式，与 $E$ 的选择无关。对一般迹类，$D$ 在 $\|\cdot\|_1$ 下连续，故这个定义也等于任意迹范数逼近的有限秩行列式极限。

**证明。** 对有限秩算子，可取包含与全部正奇异值对应的左右奇异向量的 $E$。在由相应正交分解构造的外幂基中，凡外积中含有属于 $E^\perp$ 的因子时，其外幂算子像为零。因此外幂迹等于有限维上的外幂迹。以 $E$ 的正交归一基计算，$\bigwedge^k T$ 的对角元恰是 $T$ 的 $k$ 阶主子式；普通行列式 $\det(I_E+T|_E)$ 展开为各阶主子式之和（包括零阶的一），故等于所定义级数。扩充 $E$ 仅增添恒等块，故行列式不变。

对连续性，先证明每个固定 $k\ge1$ 的外幂在迹范数下连续。两个迹类算子的 Hilbert 张量积具有奇异值为各个原奇异值的两两乘积：由两组奇异向量的张量积表示可验证。因此其迹范数为两迹范数的乘积；有限个张量因子同理。用张量积的望远镜差
$$
 T^{\otimes k}-S^{\otimes k}
  =\sum_{j=0}^{k-1} T^{\otimes j}\otimes(T-S)\otimes S^{\otimes(k-1-j)}
$$
结合压缩到反对称子空间时的理想估计，得到
$$
 \|\bigwedge\nolimits^k T-\bigwedge\nolimits^k S\|_1
 \le\|T-S\|_1\sum_{j=0}^{k-1}\|T\|_1^j\|S\|_1^{k-1-j}.
$$
在迹范数有共同上界 $M$ 的集合内，行列式的级数尾项绝对值不超过 $\sum_{k>N}M^k/k!$，一致趋零。由级数尾项的一致收敛及各项的连续性，得到 $D$ 的连续性。最后使用有限秩稠密性及已证有限维兼容，得到后一结论。关于无限行列式的更深入谱论可阅读 [Simon 的原论文](https://www.sciencedirect.com/science/article/pii/0001870877900573)。

## 52.3 乘法性与可逆性

**定理 52.3（乘法与非零判据）。** 对迹类 $T,S$，
$$
 D(T+S+TS)=D(T)D(S).
$$
而 $D(T)\ne0$ 当且仅当 $I+T$ 为有界可逆算子。

**证明。** 若 $T,S$ 都有限秩，取共同的有限维空间包含两者全部左右奇异方向，由有限维兼容性还原为 $\det((I+T)(I+S))=\det(I+T)\det(I+S)$ 的有限矩阵乘法性。现在取迹范数收敛的有限秩逼近 $T_n,S_n$，由理想估计，
$$
 \|T_nS_n-TS\|_1\le
       \|T_n-T\|_1\|S_n\|+\|T\|\|S_n-S\|_1\ \longrightarrow 0 .
$$
对有限秩乘法恒等式应用定理 52.2 的连续性即得结论。

若 $I+T$ 可逆，则其逆为 $I+S$，其中 $S=-(I+T)^{-1}T$ 仍是迹类。两因子相乘为恒等，故由乘法性 $D(T)D(S)=1$，从而 $D(T)\ne0$。若 $I+T$ 不可逆，由紧算子的 Fredholm 择一定理，存在非零向量 $v$ 使 $(I+T)v=0$。取 $P$ 为投影到 $\mathbb Cv$ 的正交投影，就有 $(I+T)(I+P)=I+T$，因为 $(I+T)P=0$。由有限秩公式 $D(P)=2$。由乘法性得到 $D(T)=2D(T)$，即 $D(T)=0$。此证明不要求 $T$ 正规或自伴。

## 52.4 迹幂级数与参数导数

**定理 52.4（迹幂与变化率）。** 对迹类 $T$，若 $\|T\|<1$（这里是算子范数），则
$$
 D(T)=\exp\left(\sum_{m=1}^\infty
             \frac{(-1)^{m+1}}m\operatorname{Tr}(T^m)\right).
$$
另外，当 $I+zT$ 可逆时，整函数 $d(z)=D(zT)$ 满足
$$
 d'(z)=d(z)\operatorname{Tr}\bigl((I+zT)^{-1}T\bigr).
$$

**证明。** 由理想估计有 $\|T^m\|_1\le\|T\|^{m-1}\|T\|_1$，故迹幂级数绝对收敛。有限秩时，在相应有限维空间内三角化矩阵：设对角本征值为 $\lambda_j$，则 $|\lambda_j|\le\|T\|<1$，且 $\operatorname{Tr}T^m=\sum_j\lambda_j^m$。对每个 $\lambda_j$ 使用 $\exp(\sum_{m\ge1}(-1)^{m+1}\lambda_j^m/m)=1+\lambda_j$ 后相乘，即得有限维行列式。一般迹类 $T$ 的奇异值截断 $T_n$ 满足 $\|T_n\|\le\|T\|<1$、$\|T_n\|_1\le\|T\|_1$。由幂差望远镜恒等式及理想性，对固定 $m\ge1$ 有 $\|T_n^m-T^m\|_1\le m\|T\|^{m-1}\|T_n-T\|_1\to0$（$m=1$ 的系数为一）。上述绝对收敛估计又给统一的级数尾界，故由行列式连续性取极限得到第一式。该指数表达式无需在整个可逆域内选择对数的连续分支。

对求导公式，固定 $z$ 使 $I+zT$ 可逆，令 $B=(I+zT)^{-1}T$，由理想性 $B$ 为迹类。分解
$$
 I+(z+h)T=(I+zT)(I+hB).
$$
乘法性给 $d(z+h)=d(z)D(hB)$，而第二节的幂级数给出 $D(hB)=1+h\operatorname{Tr}B+O(|h|^2)$。除以 $h$ 取极限，得到所求导数公式。

## 习题

<div data-mb-exercise="ch52-ex01">

**52.1　秩一扰动的 Fredholm 行列式。** 对 $T=R_{x,y}$，求 $D(zT)$ 并给出 $I+zT$ 不可逆的全部参数。若 $\langle x,y\rangle=0$，判定 $T\ne0$ 时的可逆性。

</div>

<div data-mb-exercise="ch52-ex02">

**52.2　有限秩投影的行列式与导数。** 若 $P$ 为秩 $r$ 的正交投影，写出 $d(z)=D(zP)$，并在 $z\ne-1$ 时直接验证定理 52.4 的导数公式。

</div>

<div data-mb-exercise="ch52-ex03">

**52.3　对角算子的无限乘积表示。** 在 $\ell^2$ 上令 $Te_j=2^{-j}e_j$、$j\ge1$。证明 $D(zT)=\prod_{j\ge1}(1+z\,2^{-j})$ 在紧集上一致收敛，算出 $d'(0)$，并确定所有零点。

</div>

<div data-mb-exercise="ch52-ex04">

**52.4　Hilbert–Schmidt 范数下普通行列式不连续。** 令 $T e_j=e_j/j$，$T_N$ 为前 $N$ 项的有限秩截断。证明它们在算子范数及 Hilbert–Schmidt 范数下收敛于 $T$，却满足 $D(T_N)=N+1$。据此说明为何普通行列式不能按上述任一范数作连续延拓。

</div>

<div data-mb-exercise="ch52-ex05">

**52.5　Hilbert–Schmidt 乘积的行列式交换恒等式。** 若 $A,B\in\mathcal S_2$，证明 $D(AB)=D(BA)$。提示：先在有限维对块矩阵 $\begin{pmatrix}I&A\\-B&I\end{pmatrix}$ 作两种块消元，再取 Hilbert–Schmidt 逼近极限。

</div>

[本章习题解答](SOLUTIONS.md#第五十二章)
