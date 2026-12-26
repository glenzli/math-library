# 第四十四章　不再要求节点数恰好最少，怎样用再生核能量衡量球面求积的误差

上一章发现，当球面求积节点数恰等于平方精确性要求的函数空间维数时，再生核的方阵等距条件会强制等权和特定夹角。但一般节点数更多，或仅要求近似积分精确时，方阵论证不再适用。本章保留完整的矩阵信息，构造一个非负的核能量缺口，证明它能同时控制一族函数的配对积分误差、可行权重与近紧节点的夹角，并明确定量比较独立均匀节点的平均缺口。

## 44.1　带权函数取值矩阵

设 $\sigma$ 为球面 $S^2$ 上归一化的旋转不变面积测度。令 $\mathcal W$ 为上一章所用的有限维实连续函数空间，关于内积 $\langle f,g\rangle=\int fg\,d\sigma$ 有维数 $d\ge1$，且对所有旋转作用不变。取标准正交基 $\phi_1,\ldots,\phi_d$，记列向量
$$
 \Phi(u)=(\phi_1(u),\ldots,\phi_d(u))^{\mathsf T},\qquad
 K(u,v)=\Phi(u)^{\mathsf T}\Phi(v).
$$
由第四十三章，$K(u,u)=d$ 对任意球面点成立。对任意 $N\ge1$ 个节点 $u_i$ 和正权重 $w_i>0$，假设 $\sum_iw_i=1$。取值矩阵 $F$ 的第 $i$ 行为 $\sqrt{w_i}\Phi(u_i)^{\mathsf T}$，定义
$$
 G=F^{\mathsf T}F=\sum_{i=1}^Nw_i\Phi(u_i)\Phi(u_i)^{\mathsf T}.
 \tag{44.1}
$$
$G$ 为半正定对称矩阵，且
$\operatorname{tr}G=\sum_iw_i K(u_i,u_i)=d$。若 $f,g\in\mathcal W$ 的基系数为 $a,b$，则
$$
 \sum_iw_if(u_i)g(u_i)-\langle f,g\rangle
 =a^{\mathsf T}(G-I)b.
 \tag{44.2}
$$
因此平方精确性等价于 $G=I_d$；更一般地，偏离单位矩阵的量给所有配对积分误差。

## 44.2　核能量的非负缺口

**定理 44.1（核能量与矩阵误差）。** 定义平方核能量
$$
 \mathcal E=\sum_{i,j=1}^N w_iw_j K(u_i,u_j)^2,
 \qquad D=\mathcal E-d.
 \tag{44.3}
$$
则
$$
 D=\|G-I\|_{\mathrm F}^2\ge0
 \tag{44.4}
$$
（$\mathrm F$ 表示 Frobenius 范数）。$D=0$ 当且仅当全部 $\mathcal W$ 中的函数配对求积精确。对任意 $f,g\in\mathcal W$，
$$
 \left|\sum_iw_i f(u_i)g(u_i)-\int fg\,d\sigma\right|
 \le \sqrt D\,\|f\|_{L^2(\sigma)}\|g\|_{L^2(\sigma)}.
 \tag{44.5}
$$

**证明。** 展开 $G^2$ 并求迹，利用
$$
 \operatorname{tr}[\Phi(u_i)\Phi(u_i)^{\mathsf T}
                  \Phi(u_j)\Phi(u_j)^{\mathsf T}]
       =K(u_i,u_j)^2
$$
得 $\operatorname{tr}G^2=\mathcal E$。由于 $G$ 对称且迹为 $d$，
$$
 \|G-I\|_{\mathrm F}^2
   =\operatorname{tr}(G-I)^2
   =\mathcal E-2d+d=D.
$$
Frobenius 范数为零当且仅当 $G=I$，结合 (44.2) 即得精确性等价。再由
$|a^{\mathsf T}(G-I)b|\le\|G-I\|_2\|a\|_2\|b\|_2$、
$\|G-I\|_2\le\|G-I\|_{\mathrm F}$ 及正交基的范数关系，得到 (44.5)。证毕。

这里 $\mathcal E$ 含有 $i=j$ 的自作用项，与仅求不同节点的平方核总和不同。将对角项分离得
$$
 D=d^2\sum_iw_i^2-d+
                      \sum_{i\ne j}w_iw_j K(u_i,u_j)^2 .
 \tag{44.6}
$$
尤其若 $D=0$，有 $\sum_iw_i^2\le1/d$，结合 Cauchy–Schwarz 的 $\sum_iw_i^2\ge1/N$，再次得到 $N\ge d$。若 $N=d$，(44.6) 要求两类非负余量同时为零：权重相等且不同节点之间的核恰为零，复核上一章的方阵结论。

## 44.3　误差怎样限制权重集中与近紧节点

令 $\varepsilon=\sqrt D$。由 (44.4)，$G$ 的全部特征值都属于 $[1-\varepsilon,1+\varepsilon]$。当 $\varepsilon<1$，这还证明 $G$ 可逆，从而 $N\ge d$。更细地，

**命题 44.2（单权与核的约束）。** 对任意节点 $i$，
$$
  d w_i\le1+\varepsilon .
 \tag{44.7}
$$
若 $D=0$，还满足
$$
 \sum_{j\ne i} w_j K(u_i,u_j)^2=d(1-dw_i).
 \tag{44.8}
$$
若节点数恰为 $N=d$ 且 $\varepsilon<1$，则
$$
 |dw_i-1|\le\varepsilon,\qquad
 |K(u_i,u_j)|\le\frac{d\varepsilon}{1-\varepsilon}
                   \quad(i\ne j).
 \tag{44.9}
$$

**证明。** 由 (44.1)，$G-w_i\Phi(u_i)\Phi(u_i)^{\mathsf T}$ 半正定，取单位向量 $\Phi(u_i)/\sqrt d$ 的二次型，得到
$d w_i\le \Phi(u_i)^{\mathsf T}G\Phi(u_i)/d\le1+\varepsilon$。
若 $G=I$，则
$$
 \sum_jw_j K(u_i,u_j)^2
 =\Phi(u_i)^{\mathsf T}G\Phi(u_i)=d,
$$
扣去 $w_i d^2$ 得 (44.8)。

若 $N=d$，$F$ 为方阵且 $G$ 可逆，所以 $FF^{\mathsf T}$ 与 $F^{\mathsf T}F$ 具有相同特征值（由 $F(F^{\mathsf T}F)F^{-1}=FF^{\mathsf T}$）。因此 $\|FF^{\mathsf T}-I\|_2\le\varepsilon$。对角元素为 $dw_i$，立即得第一个界；非对角元素为 $\sqrt{w_iw_j}K(u_i,u_j)$，其绝对值至多 $\varepsilon$。由于每个 $w_i\ge(1-\varepsilon)/d$，即得第二界。证毕。

若 $N>d$，不能再断言 $\|FF^{\mathsf T}-I_N\|_2\le\varepsilon$，因为 $FF^{\mathsf T}$ 至少有 $N-d$ 个零特征值。因而 (44.9) 的近等权和近两两核正交只针对近紧的 $N=d$ 情形成立。一般 $N\ge d$ 仍可用单权上界 (44.7)。

例如取 $\mathcal W=\mathcal P_1$，即次数不超过一的球面限制空间，$d=4$，核为 $K(u,v)=1+3u\cdot v$。若使用四个节点且 $D<1$，则 (44.9) 给
$$
 |u_i\cdot u_j+1/3|\le
                 \frac{4\sqrt D}{3(1-\sqrt D)}.
$$
当缺口很小时，不同节点的内积必须接近正四面体的值 $-1/3$。这不是说节点已精确形成某个四面体，却给出了可从核误差直接核对的量化几何信息。

## 44.4　近似秩不足的不可逾越误差

**命题 44.3（秩不足给出缺口下界）。** 若 $N<d$，则
$$
 D\ge d^2/N-d.
 \tag{44.10}
$$
更一般若 $\operatorname{rank}G=r$，则 $D\ge d^2/r-d$（$r\ge1$）。等号当且仅当非零特征值全等于 $d/r$；对于前一个界还需 $r=N$。

**证明。** $G\ge0$，迹为 $d>0$，其 $r$ 个非零特征值 $\lambda_1,\ldots,\lambda_r$ 满足 $\sum\lambda_j=d$。Cauchy–Schwarz 给 $\sum\lambda_j^2\ge d^2/r$，等号恰在所有非零值相等时成立。代入 (44.3)、(44.4)，得 $D\ge d^2/r-d$。又 $r\le N$，当 $N<d$ 得所需界；两次不等式要同时取等，必须有 $r=N$ 且非零特征值相等。证毕。

同一个界也可从 (44.6) 和 $\sum_iw_i^2\ge1/N$ 得到，但谱证明说明缺口来自哪些失去的函数方向。即便很巧妙地选择节点，若 $N<d$，仍不可能在全部配对函数上取得任意小的平方核缺口。

## 44.5　独立均匀节点给出的平均基准

假设 $u_1,\ldots,u_N$ 独立服从 $\sigma$，权重为预先给定的正数且和一。每个点的 $\Phi$ 长度恒为 $\sqrt d$，而 $\mathbb E[\Phi(u)\Phi(u)^{\mathsf T}]=I$（正交归一性）。由核的再生公式，对固定 $u$，
$$
 \int K(u,v)^2d\sigma(v)
 =\sum_{j,k}\phi_j(u)\phi_k(u)
            \int\phi_j(v)\phi_k(v)d\sigma(v)=d.
 \tag{44.11}
$$
因此独立节点 $i\ne j$ 满足 $\mathbb E K(u_i,u_j)^2=d$，对角项恒为 $d^2$，由 (44.3) 得

**定理 44.4（独立球面节点的平均缺口）。**
$$
 \mathbb E D=d(d-1)\sum_iw_i^2.
 \tag{44.12}
$$
在固定 $N$ 的全部确定正权中，等权 $w_i=1/N$ 使右侧最小，平均缺口为 $d(d-1)/N$。

**证明。** 按对角、非对角项分别取期望，有
$\mathbb E\mathcal E=d^2\sum_iw_i^2+d(1-\sum_iw_i^2)$。减去 $d$ 即得第一式；等权极小性由 Cauchy–Schwarz 直接得到（$d=1$ 时各权都给零）。证毕。

例如 $d=4$、四个等权均匀独立节点的平均缺口为三，而正四面体的确定四节点规则缺口为零。对某个随机结果的误差可以通过 (44.5) 判断；对设计一般性的均方基准，(44.12) 则说明无需先知道节点的详细位置。该期望式不保证每个随机样本都能达到平均值。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1　重复方向的能量。** 若所有节点都放在同一方向 $u$，且任意正权和一，求 $G$ 的谱、$\mathcal E$ 与 $D$。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2　秩不足缺口。** 取 $\mathcal W=\mathcal P_1$，仅有三个节点，证明任何权重和节点选择的缺口至少为 $4/3$；若只有两个节点，下界是多少？

</div>

<div data-mb-exercise="ch44-ex03">

**44.3　权重与误差证书。** 已知 $d=4$ 且 $D\le1/100$，求单权上界。若节点恰好四个，给权重下界与两点核绝对值上界。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4　随机基准。** 对 $\mathcal W=\mathcal P_1$，取独立均匀方向十六个且等权，计算 $\mathbb E D$。若取三十二个等权节点，平均缺口怎样变化？

</div>

<div data-mb-exercise="ch44-ex05">

**44.5　正交坐标三个节点。** 取 $\mathcal W=\mathcal V_1$（齐次线性限制，$d=3$），以三个坐标单位向量作为等权节点，直接写出 $G$ 并计算 $D$。解释为何它并不因此精确积分所有一次球面函数（含常数的空间不同）。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
