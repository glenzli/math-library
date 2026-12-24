# 第十八章　矩阵的相对熵为何非负，平衡态为何唯一

比较两个概率分布时，常能用逐项的对数比来衡量差异。密度矩阵却不一定能在同一组基上对角化，直接拿它们的特征值逐个相除没有意义。真正的量是把第一矩阵对第二矩阵的对数取迹；谱基之间的交叠负责把两组不同的特征方向对应起来。用它既可证明熵的基本不等式，也能推导无需额外假设的有限维 Gibbs 变分公式。

## 18.1 两套谱基之间的交叠给出 Klein 不等式

本章只用有限维复 Hilbert 空间。密度矩阵 $\rho$ 是半正定、迹为一的算子，记 $\operatorname{supp}\rho=(\ker\rho)^\perp$。所有对数用自然底数。定义
$$
 S(\rho)=-\operatorname{tr}(\rho\log\rho),\qquad
 D(\rho\Vert\sigma)=\operatorname{tr}(\rho\log\rho)-\operatorname{tr}(\rho\log\sigma).
 \tag{18.1}
$$
这里 $0\log0=0$；第二个量只在 $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ 时按公式计算，即把 $\log\sigma$ 限在其支撑内，否则定义为 $+\infty$。称 $S$ 为 von Neumann 熵，$D$ 为量子相对熵。它的两个参数有不同角色，不假定互换后结果不变。

**定理 18.1（Klein 不等式与等号）。** 对同一空间上的密度矩阵，总有 $D(\rho\Vert\sigma)\ge0$，且等号当且仅当 $\rho=\sigma$。

**证明。** 取两矩阵的完整谱分解，写 $\rho=\sum_a r_a|u_a\rangle\langle u_a|$、$\sigma=\sum_b s_b|v_b\rangle\langle v_b|$，其中两套向量都是完整的正交规范基（包括零特征值方向）。令 $w_{ab}=|\langle u_a,v_b\rangle|^2$。每行与每列之和都为一。支持包含时，任何 $r_a>0,s_b=0$ 的位置必有 $w_{ab}=0$；正权的项可写成
$$
 D(\rho\Vert\sigma)
 =\sum_{a,b:w_{ab}>0}w_{ab}\bigl(r_a\log(r_a/s_b)-r_a+s_b\bigr).
 \tag{18.2}
$$
此式中两线性修正的总值为零，由行列和与迹为一得到。对 $r,s>0$，括号非负，因为函数 $x\mapsto x\log x-x+1$ 在 $x=1$ 处唯一取最小值零（导数为 $\log x$）；令 $x=r/s$ 后乘 $s$ 即得。若 $r=0,s>0$，括号取极限值 $s$；若二者同零，取值零。若支撑不包含，原定义本来给无穷。故非负性在所有情形成立。

若相对熵为零，每个具有正交叠的谱对都必须满足 $r_a=s_b$。于是固定 $u_a$，将它沿所有 $v_b$ 展开，非零分量只会落在 $\sigma$ 的特征值为 $r_a$ 的特征空间内。因此 $\sigma u_a=r_a u_a=\rho u_a$，对完整基成立，所以矩阵相等。反过来相等时显然为零。

这一证明不能替换为将 $r_a,s_a$ 依大小排好后相除；真正进入和式的是两个谱基之间的交叠，而它们记录了非交换情形的信息。

## 18.2 把指数归一化就取到变分最大值

**定理 18.2（带参考态的 Gibbs 变分原则）。** 若 $\sigma>0$ 是正定密度矩阵、$H$ 任意 Hermitian 矩阵，则
$$
 \log\operatorname{tr} e^{\log\sigma+H}
   =\max_{\rho}\bigl\{\operatorname{tr}(\rho H)-D(\rho\Vert\sigma)\bigr\},
 \tag{18.3}
$$
其中最大值在全体密度矩阵上取，且唯一最大者为
$$
 \tau=\frac{e^{\log\sigma+H}}{\operatorname{tr}e^{\log\sigma+H}} .
$$

**证明。** 置 $Z=\operatorname{tr} e^{\log\sigma+H}$，则 $\tau>0$，由 Hermitian 矩阵函数演算，$\log\tau=\log\sigma+H-(\log Z)I$。对任一密度矩阵代入 (18.1)，得到恒等式
$$
 D(\rho\Vert\tau)
 =D(\rho\Vert\sigma)-\operatorname{tr}(\rho H)+\log Z .
$$
由定理 18.1，左侧非负且恰在 $\rho=\tau$ 时为零，整理便是结论。这里始终使用 $e^{\log\sigma+H}$，没有偷偷将它写成 $\sigma e^H$；当 $\sigma,H$ 不交换时那样分开是错的。

特别地，取 $\sigma=I/d$（空间维数 $d$），就有 $D(\rho\Vert I/d)=\log d-S(\rho)$。故熵最大值为 $\log d$，唯一最大者是均匀态。若取 $H=-\beta E$ 而 $E$ 为给定 Hermitian 能量算子，(18.3) 又给
$$
 \max_\rho \{S(\rho)-\beta\operatorname{tr}(\rho E)\}
 =\log\operatorname{tr}e^{-\beta E}.
$$
此结论不要求 $\beta$ 为正，因为有限维的所有指数都存在。

## 18.3 混合为何增熵，联合熵为何不超过边缘熵之和

**推论 18.3（混合的熵差）。** 给密度矩阵 $\rho_j$ 与正概率 $p_j$，设 $\bar\rho=\sum_j p_j\rho_j$，则
$$
 S(\bar\rho)-\sum_jp_jS(\rho_j)
 =\sum_jp_jD(\rho_j\Vert\bar\rho)\ge0 .
 \tag{18.4}
$$
等号仅当所有 $\rho_j$ 相同（若允许零权，只检查正权项）。

**证明。** 由于 $\bar\rho\ge p_j\rho_j$，任何位于 $\bar\rho$ 核的向量也被每个 $\rho_j$ 杀掉，故右侧全部有限。在 $\bar\rho$ 的支撑上展开定义，第二项的加权和为 $\operatorname{tr}(\bar\rho\log\bar\rho)$，第一项为 $-\sum_jp_jS(\rho_j)$。这给恒等式。非负与等号分别由定理 18.1 得出：每个正权的相对熵为零才可能有总和为零。

**命题 18.4（张量积的可加性及子可加性）。** 对乘积密度矩阵，
$$
 S(\rho_A\otimes\rho_B)=S(\rho_A)+S(\rho_B),\qquad
 D(\rho_A\otimes\rho_B\Vert\sigma_A\otimes\sigma_B)
   =D(\rho_A\Vert\sigma_A)+D(\rho_B\Vert\sigma_B).
$$
而对任意联合态 $\rho_{AB}$，取边缘 $\rho_A=\operatorname{tr}_B\rho_{AB}$、$\rho_B=\operatorname{tr}_A\rho_{AB}$，有
$$
 S(\rho_A)+S(\rho_B)-S(\rho_{AB})
 =D(\rho_{AB}\Vert\rho_A\otimes\rho_B)\ge0.
 \tag{18.5}
$$
(18.5) 的等号恰当 $\rho_{AB}=\rho_A\otimes\rho_B$。

**证明。** 在各因子的谱基中，乘积特征值是各自特征值的乘积；在相应支撑上，对数满足 $\log(\rho_A\otimes\rho_B)=(\log\rho_A)\otimes I+I\otimes(\log\rho_B)$。用迹的乘积性得到两个可加公式。如果相对熵的某一项不满足支撑包含，非零乘积向量也失去包含条件，故无穷情形的等式仍成立。

对联合态，先核对支撑：若 $a\in\ker\rho_A$，在 $B$ 上取正交基 $b_j$，则 $0=\langle a,\rho_Aa\rangle=\sum_j\langle a\otimes b_j,\rho_{AB}(a\otimes b_j)\rangle$。各项非负，所以各为零。半正定性又使这相当于 $\rho_{AB}(a\otimes b_j)=0$（对其半正定平方根看范数即可）。同样 $\rho_{AB}$ 杀掉 $A\otimes\ker\rho_B$。故 $\operatorname{supp}\rho_{AB}\subseteq\operatorname{supp}\rho_A\otimes\operatorname{supp}\rho_B$。在这个支撑上展开 $\log(\rho_A\otimes\rho_B)$，用 $\operatorname{tr}(\rho_{AB}(X\otimes I))=\operatorname{tr}(\rho_A X)$ 和另一因子的等式，就得到 (18.5)。非负性与等号再由定理 18.1。下一章要进一步说明，这种相对熵在取边缘时只会减少；那是比单纯非负更强的结论。

## 习题

<div data-mb-exercise="ch18-ex01">

取 $\sigma=\operatorname{diag}(3/4,1/4)$ 与纯态 $\rho=vv^\dagger$，$v=(1,1)^\mathsf T/\sqrt2$。分别求 $D(\rho\Vert\sigma)$、$D(\sigma\Vert\rho)$，指出它们为何不同。

</div>

<div data-mb-exercise="ch18-ex02">

在二维空间混合两个互相正交的纯态，权重为 $p,1-p$，其中 $0<p<1$。用 (18.4) 的相对熵恒等式计算混合后的熵，并求最大权重配置。

</div>

<div data-mb-exercise="ch18-ex03">

在 $\mathbb C^2\otimes\mathbb C^2$ 上考虑纯态 $\rho_{AB}=vv^\dagger$、$v=(|00\rangle+|11\rangle)/\sqrt2$。计算两个边缘态、三个熵以及式 (18.5) 左右两侧的值。

</div>

<div data-mb-exercise="ch18-ex04">

仍取 $\sigma=\operatorname{diag}(3/4,1/4)$，令 $H=h\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$，$h\ne0$。用二阶 Hermitian 矩阵的平方来直接算 (18.3) 的最大值与唯一最大者，不用将指数拆成两个乘积。

</div>

<div data-mb-exercise="ch18-ex05">

令二维能量算子 $E=\operatorname{diag}(0,\Delta)$，$\Delta>0$。在所有满足 $\operatorname{tr}(\rho E)=q\Delta$、$0<q<1$ 的密度矩阵中求最大熵及其唯一达到者，包括 $q>1/2$ 的情况。

</div>
