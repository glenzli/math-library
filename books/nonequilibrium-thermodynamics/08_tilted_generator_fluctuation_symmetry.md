# 第八章　倾斜生成元与长期涨落对称

短记录的熵产分布可以用每一条路径的概率来比较。但观察时间变长后，逐条枚举路径很快就失去可行性。有没有一个仍只与状态数同阶的对象，能量出稀有负熵产的指数尺度？本章把每次跳跃按它的熵增乘一个权重，得到一族通常不守恒的矩阵。它们的半群能精确计算有限时的指数矩，而其中最大的实特征值控制长期增长。第七章的正反对称，从逐路径换元变成这族矩阵之间的转置相似关系。

## 8.1　指数权重为何只改非对角项

沿用第七章的记号，行生成元 $Q$ 的非对角项为 $k_{ij}$，对角项为 $-\lambda_i$。对任一实数 $\theta$，定义倾斜生成元
$$
(L_\theta)_{ij}=
\begin{cases}
 k_{ij}e^{-\theta s_{ij}},& i\ne j\text{ 且为边},\\
 0,&i\ne j\text{ 且非边},\\
 -\lambda_i,&i=j.
\end{cases}
\tag{8.1}
$$
这里改变的是每次跳跃的因子，不是过程的等待率。若把对角项也改成新的非对角项行和的负值，就把一个权重矩阵误作新马尔可夫链，反而丢失了要算的指数矩。

**命题 8.1（加权半群）。** 对列函数 $f$，有
$$
(e^{TL_\theta}f)(i)=\mathbb E_i[e^{-\theta\Sigma_T} f(X_T)],
\qquad
\mathbb E_\pi e^{-\theta\Sigma_T}=\pi e^{TL_\theta}\mathbf1 .
\tag{8.2}
$$
在 $\mathbb E_i$ 中，路径的初始状态固定为 $i$，但 $\Sigma_T$ 的每个跳增量仍使用由稳态 $\pi$ 定义的 $s_{ij}$。

**证明。** 熵产沿时间拼接相加，指数权重因此相乘；由马尔可夫性，右边定义的算子 $P_T^\theta$ 满足半群等式。短区间长 $h$ 内，不跳给 $(1-\lambda_i h)f(i)+O(h^2)$，一次 $i\to j$ 跳给 $k_{ij}h e^{-\theta s_{ij}}f(j)+O(h^2)$。两跳及以上的加权贡献为 $O(h^2)$：跳数由最大率的 Poisson 时钟支配，而每次跳的绝对权重被有限常数控制。故 $P_h^\theta=I+hL_\theta+O(h^2)$。半群等式给出线性常微分方程 $dP_T^\theta/dT=L_\theta P_T^\theta$，初值 $I$ 的解就是矩阵指数。最后按 $\pi$ 平均并取 $f=\mathbf1$。

## 8.2　转置相似与最大实特征值

令 $D=\operatorname{diag}(\pi_i)$。对各边 $s_{ji}=-s_{ij}$，以及 $\pi_j k_{ji}/\pi_i=k_{ij}e^{-s_{ij}}$。逐项核对式 (8.1)，得到
$$
L_\theta=D^{-1}L_{1-\theta}^{\,\mathsf T}D.
\tag{8.3}
$$
用矩阵指数代换后，再利用 $\pi=\mathbf1^{\mathsf T}D$，(8.2) 也推出任意固定 $T$ 下的指数矩在 $\theta$ 与 $1-\theta$ 处相等。这和第七章逐路径证明相呼应，但不需要再次列举路径。

**定理 8.2（长期指数矩与涨落对称）。** 对每个 $\theta\in\mathbb R$，存在极限
$$
g(\theta)=\lim_{T\to\infty}T^{-1}\log\mathbb E_\pi e^{-\theta\Sigma_T},
$$
且 $g(\theta)$ 等于 $L_\theta$ 的最大实部特征值，它是实的单特征值。函数 $g$ 凸，满足 $g(\theta)=g(1-\theta)$、$g(0)=g(1)=0$，且
$$
g'(0)=-\sum_{i\ne j}\pi_i k_{ij}s_{ij}.
\tag{8.4}
$$

**外部输入。** 使用有限不可约非负矩阵的 Perron–Frobenius 定理：谱半径是有严格正右特征向量的单实特征值，其他特征值的模不超过它。

**证明。** 取 $c>\max_i\lambda_i$。$L_\theta+cI$ 非负，且因原图连通双向而不可约；它的谱半径 $R_\theta$ 有正右向量 $u_\theta$。因此 $h_\theta=R_\theta-c$ 为 $L_\theta$ 的最大实部特征值。实部相等的其他根在加 $c$ 后必须也有实部为 $R_\theta$，由模不超过 $R_\theta$ 它只能也是 $R_\theta$，而后者是单根。由于 $e^{TL_\theta}=e^{-cT}e^{T(L_\theta+cI)}$ 按元素非负，取正常数 $b_-,b_+$ 使 $b_-u_\theta\le\mathbf1\le b_+u_\theta$，可得
$$
b_-(\pi u_\theta)e^{T h_\theta}\le
\pi e^{T L_\theta}\mathbf1\le b_+(\pi u_\theta)e^{T h_\theta}.
$$
取对数并除以 $T$，两边都趋于 $h_\theta$。因此这里不需要先假设由某个谱展开主项支配。

对每个固定 $T$，Hölder 不等式给出 $T^{-1}\log\mathbb E_\pi e^{-\theta\Sigma_T}$ 的凸性，取极限保留凸性。相似式 (8.3) 给对称；$\theta=0$ 时有 $L_0=Q$、$Q\mathbf1=0$，由上述增长公式 $g(0)=0$，所以 $g(1)=0$。为求导，在 $\theta=0$ 附近取满足 $\pi u_\theta=1$ 的可微右特征向量。该局部选择由单特征值保证：对方程 $L_\theta u-hu=0,\ \pi u=1$ 用隐函数定理，其在 $(\mathbf1,0)$ 对 $(u,h)$ 的导数是 $(v,b)\mapsto(Qv-b\mathbf1,\pi v)$。若像为零，左乘 $\pi$ 得 $b=0$，再用零特征值单重与 $\pi v=0$ 得 $v=0$，故有限维导数可逆。在 $\theta=0$ 微分特征值等式，再左乘 $\pi$，用 $\pi Q=0$，得到 $g'(0)=\pi L'_0\mathbf1$，即 (8.4)。

## 8.3　怎样读一个指数上界

对任一 $\theta\ge0$ 与实阈值 $a$，事件 $\Sigma_T/T\le a$ 蕴含 $e^{-\theta\Sigma_T}\ge e^{-T\theta a}$，故
$$
\limsup_{T\to\infty}T^{-1}\log\mathbb P_\pi(\Sigma_T/T\le a)
   \le \inf_{\theta\ge0}\bigl(g(\theta)+\theta a\bigr).
\tag{8.5}
$$
这是上界，并未证明任意 $a$ 都能达到。另记 $I(s)=\sup_{\theta\in\mathbb R}\{-\theta s-g(\theta)\}$；单独从换元 $\theta\mapsto1-\theta$ 得
$$
I(-s)=I(s)+s .
\tag{8.6}
$$
等式即便某个上确界为无穷也成立，但把 $I$ 认作一个完整的大偏差率函数还需另作概率下界。练习 8.4 对均匀环的一条边界事件补上一个可检查的下界。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 对第七章的均匀环，直接从 $L_\theta$ 的行和求 $g(\theta)$，再证明在 $\theta=1/2$ 的值为 $-(\sqrt a-\sqrt b)^2$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 验证 $L_1$ 恰是第六章练习 6.5 中倒放链的生成元。用一个均匀环说明对其他 $\theta$，$L_\theta$ 一般不是马尔可夫生成元。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 若稳态熵产率严格正，证明 $g(\theta)<0$ 对所有 $0<\theta<1$ 成立。若详细平衡成立，说明 $g$ 此时是什么函数。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对均匀环 $a,b>0$，证明
$$
\lim_{T\to\infty}T^{-1}\log\mathbb P_\pi(\Sigma_T\le0)
=-(\sqrt a-\sqrt b)^2.
$$
下界提示：考虑两个时钟都恰跳 $\lfloor T\sqrt{ab}\rfloor$ 次的事件，并用 Stirling 公式。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 令 $J=\sum_{i\ne j}\pi_i k_{ij}s_{ij}$ 为平均稳态熵产率。证明 $I(J)=0$ 与 $I(-J)=J$，并说明它们本身没有为所有事件证明精确的大偏差公式。

</div>
