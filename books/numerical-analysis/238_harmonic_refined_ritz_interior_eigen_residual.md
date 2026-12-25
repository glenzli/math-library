# 第二百三十八章 内部特征值的调和 Ritz 提取与精化 Ritz 向量

普通 Arnoldi 压缩的 Ritz 值来自将残差正交于原 Krylov 空间。若希望寻找靠近给定移位的内部特征值，通常直接使用普通 Ritz 值不够有效，而每步完整的移位逆求解可能成本过高。调和 Ritz 改变投影的测试空间，以近似逆变换的谱来提取内部候选；精化 Ritz 再对固定候选值直接最小化原残差，获得经过实际验证的向量。

## 238.1 调和 Ritz 的斜投影条件

设 $A\in\mathbb C^{n\times n}$、移位 $\tau\in\mathbb C$，$V$ 是含 $m$ 个正交归一列的试探基。记 $B=A-\tau I$，希望从 $V$ 的列空间中找候选 $x=Vy$、$\|y\|_2=1$。普通 Ritz 法要求 $V^\ast(Ax-\theta x)=0$；调和 Ritz 法则要求

$$
(BV)^\ast(Ax-\theta x)=0.
$$

令 $\mu=\theta-\tau$、$W=BV$，代入 $Ax-\theta x=Wy-\mu Vy$，得到小矩阵广义特征值问题

$$
W^\ast W y=\mu W^\ast V y.
$$

若 $B$ 可逆，则 $W$ 列满秩，左矩阵 $W^\ast W$ 正定；然而另一矩阵 $W^\ast V$ 可能奇异或非正规，不能不经检查就直接求其逆。实际计算可将其视为一个正则矩阵铅笔（因为左矩阵可逆，行列式在 $\mu=0$ 不为零），并区分有限候选与无穷值。有限 $\mu$ 也不能恰为0，否则左矩阵的正定性与 $y\ne0$ 矛盾。

如果 $B$ 不可逆但 $W$ 仍列满秩，这个调和投影方程依然可以构造，但以下变换为 $B^{-1}$ 的解释不再成立。若 $W$ 丢秩，则还需要重新审查试探空间及已包含的零残差方向。

## 238.2 它为什么对应内部谱的逆变换

在 $B$ 可逆且 $\mu\ne0$ 的条件下，令 $w=Wy$。因为 $B^{-1}w=Vy$，广义方程等价于

$$
W^\ast(B^{-1}w-\mu^{-1}w)=0,\qquad w\in\operatorname{ran}W.
$$

这正是对 $B^{-1}$ 在子空间 $\operatorname{ran}W$ 上施加的普通 Ritz 条件（如果需要标准正交基，可先对 $W$ 作 QR 分解）。变换的目标是 $B^{-1}$ 的特征值 $1/(\lambda-\tau)$，与原矩阵内部靠近 $\tau$ 的特征值对应。因此调和 Ritz 让投影条件具有移位逆变换的解释，而不必在原 Arnoldi 构造中反复显式应用 $B^{-1}$。

但这种解释并不保证每个调和 Ritz 值都接近真实目标特征值。它仍然是一个投影近似，小广义特征值问题也可能病态；特别是候选分母接近零或非正常规模时，不能仅凭调和 Ritz 值的大小给出原谱编号或前向误差证书。

## 238.3 利用 Arnoldi 小关系构造调和矩阵

设精确 Arnoldi 给

$$
AV_m=V_{m+1}\overline H_m ,
$$

其中 $\overline H_m$ 是在上 Hessenberg 小矩阵 $H_m$ 下添加一行 $h_{m+1,m}e_m^T$ 的 $(m+1)\times m$ 矩阵。记 $\overline I_m=\binom{I_m}{0}$、$J=\overline H_m-\tau\overline I_m$。则 $W=BV_m=V_{m+1}J$，因此调和 Ritz 方程可以在低维直接写成

$$
J^\ast J y=(\theta-\tau) J^\ast\overline I_m y,
$$

亦即

$$
\left((H_m-\tau I)^\ast(H_m-\tau I)+|h_{m+1,m}|^2e_me_m^T\right)y
=(\theta-\tau)(H_m-\tau I)^\ast y .
$$

它只依赖 Arnoldi 小矩阵与末行系数。即使两侧小矩阵可以显式形成，也应关注 Gram 矩阵可能带来的条件性平方；更稳定或更强的正交化计算方法可以独立使用，但最终必须检查原问题残差。在精确 Arnoldi 关系下，候选 $(\theta,V_my)$ 的原残差范数为

$$
\|(\overline H_m-\theta\overline I_m)y\|_2.
$$

实际上调和 Ritz 向量不一定是 $H_m$ 的普通特征向量，因此这里不能只保留 Arnoldi 末行分量作为总残差。

## 238.4 精化 Ritz 向量：对给定候选值再最小化残差

对于某个固定候选 $\theta$（可来自普通 Ritz、调和 Ritz 或其它方法），定义精化 Ritz 向量为

$$
x_{\rm ref}=V_m y_{\rm ref},\qquad
y_{\rm ref}\in\arg\min_{\|y\|_2=1}\|(A-\theta I)V_my\|_2 .
$$

因为精确 Arnoldi 基列正交，

$$
\min_{\|y\|_2=1}\|(A-\theta I)V_my\|_2
=\sigma_{\min}(\overline H_m-\theta\overline I_m).
$$

所以求一个小矩阵的最小右奇异向量即可得到固定 $\theta$ 下该试探空间中原残差最小的单位向量。若最小奇异值重数大于1，则精化向量可能不唯一；但最小残差值仍明确。精化不会使固定 $\theta$ 的最优残差大于之前普通或调和提取向量的残差，却不保证 $\theta$ 一定更接近真实特征值，因为它不改变候选值。对非正规矩阵，其证书仍属于第231章伪谱解释，或结合独立谱信息的前向界。

若实际 Arnoldi 关系只有误差认证 $AV_m=V_{m+1}\overline H_m+E$、$\|E\|_2\le\varepsilon$，且 $V_m,V_{m+1}$ 的正交缺陷谱范数分别不超过 $\zeta_m,\zeta_{m+1}<1$，并假设 $V_m$ 恰为 $V_{m+1}$ 的前 $m$ 列，则

$$
\frac{\|(A-\theta I)V_my\|_2}{\|V_my\|_2}
\le\frac{\sqrt{1+\zeta_{m+1}}\,\|(\overline H_m-\theta\overline I_m)y\|_2+\varepsilon}{\sqrt{1-\zeta_m}}
$$

对单位 $y$ 成立。这便于把低维最小奇异值向量的实际计算残差（而不只是理论最小值）转换成原归一化向量的后向误差。若向量恢复另有舍入，需要继续计入。若 $V_m,V_{m+1}$ 不是严格嵌套的同一保存基，则还须包含嵌套残差引入的误差项。

## 习题

<div data-mb-exercise="ch238-ex01">

取 $A=\operatorname{diag}(1,5)$、$\tau=0$、单列试探向量 $v=(1,1)^T/\sqrt2$。分别计算普通 Ritz 值与调和 Ritz 值，比较原 Ritz 残差。

</div>

<div data-mb-exercise="ch238-ex02">

对固定 $\tau$ 且 $A-\tau I$ 可逆的情况，从调和 Ritz 广义方程推出逆变换上的普通 Ritz 条件，说明 $\theta-\tau$ 为零时是否可能存在有限调和 Ritz 对。

</div>

<div data-mb-exercise="ch238-ex03">

取一份两列扩展 Arnoldi 关系（第一列恰好闭合后补入一个独立方向），其中 $H_2=\operatorname{diag}(1,3)$，末行系数 $h_{3,2}=2$ 且 $\tau=0$。构造两个调和 Ritz 小矩阵，求它们的有限广义特征值，并说明为什么第二个候选的原残差不能仅由普通 Ritz 残差公式决定。

</div>

<div data-mb-exercise="ch238-ex04">

仍用题3中的 Arnoldi 小矩阵，固定候选 $\theta=2$。计算精化 Ritz 最小残差值及可取的小单位向量。

</div>

<div data-mb-exercise="ch238-ex05">

若某固定候选值下小矩阵实际残差范数已认证至多0.001，Arnoldi 基关系误差不超过 $10^{-5}$，两组基的正交缺陷均不超过0.01，且保存基严格嵌套。计算恢复的归一化原向量残差证书。

</div>

[本章习题解答](SOLUTIONS.md#第二百三十八章)
