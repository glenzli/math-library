# 习题解答

## 第一章　二元边际与 κ

<div data-mb-solution="solution-rater-binary-feasible-counts" data-mb-for="rater-binary-feasible-counts">

**练习 1.1 解答。** 因 $a+b=19$，共同为一的数目 $m$ 可以从零到七逐个取整数。这里 $\alpha=7/20,\beta=12/20$，所以 $d=53/100$。式 (1.1) 化成 $\kappa=(5m-21)\cdot2/53$，故从 $-42/53$ 到 $28/53$，步长 $10/53$。在 $m=4$ 时得到 $-2/53$。

</div>

<div data-mb-solution="solution-rater-binary-forced-overlap" data-mb-for="rater-binary-forced-overlap">

**练习 1.2 解答。** $m$ 的下界为 $8+9-12=5$，上界为八。按行 $X=1,0$、列 $Y=1,0$ 排列，两张计数矩阵分别是

$$
\begin{pmatrix}5&3\\4&0\end{pmatrix},
\qquad
\begin{pmatrix}8&0\\1&3\end{pmatrix}.
$$

独立边际参照相同，$p_e=(8/12)(9/12)+(4/12)(3/12)=7/12$。原始一致率依次为 $5/12,11/12$，故 $\kappa$ 依次为 $-2/5,4/5$。

</div>

<div data-mb-solution="solution-rater-binary-constant-margins" data-mb-for="rater-binary-constant-margins">

**练习 1.3 解答。** 第一列全为零，所以相同的位置恰是第二列的零的位置，$p_o=1-b/n$。独立抽第一列也只能取到零，故 $p_e=1-b/n$。若 $b=0$，两者均为一，分母为零，$\kappa$ 无定义。若 $b>0$，分母为 $b/n>0$、分子为零，因此 $\kappa=0$。

</div>

<div data-mb-solution="solution-rater-binary-zero-kappa-grid" data-mb-for="rater-binary-zero-kappa-grid">

**练习 1.4 解答。** 允许的 $m$ 是 $0,1,2$，且 $\alpha=\beta=2/5$、$d=12/25$。代入得到 $\kappa=(10m-8)/12$，可取的值为 $-2/3,1/6,1$。若 $\kappa=0$，必有 $\gamma=\alpha\beta=4/25$，要求 $m=4/5$。交叠必须是整数，故零无法由单张可行表实现。

</div>

<div data-mb-solution="solution-rater-binary-relabel" data-mb-for="rater-binary-relabel">

**练习 1.5 解答。** 同时交换两列的标签，任一对的相同或不同关系不变，$p_o$ 不变。在 $p_e$ 的两个乘积中，两个共同类别的项彼此交换，故 $p_e$ 和 $\kappa$ 都保持。若只交换第二列，原来的相同变成不同，给 $p_o'=1-p_o$、$p_e'=1-p_e$。因此

$$
\kappa'=\frac{p_e-p_o}{p_e}=-\kappa\frac{1-p_e}{p_e}.
$$

在给出的表中两列逐项相同，$p_e=41/50$，原 $\kappa=1$，只交换第二列后得到 $\kappa'=-9/41$。

</div>

## 第二章　有序加权与顺序界

<div data-mb-solution="solution-rater-ordinal-three-scores" data-mb-for="rater-ordinal-three-scores">

**练习 2.1 解答。** 四个平方分歧为 $0,1,1,0$，所以 $D_o=1/2$。两列的边际相同，均值为 $5/4$，平方平均为 $9/4$，方差为 $11/16$，故 $D_e=11/8$。式 (2.1) 给出 $\kappa_2=1-4/11=7/11$。只看评分相同则 $p_o=1/2$，而三个档的边际概率为 $1/4,1/4,1/2$，从而 $p_e=3/8$，未加权的 $\kappa=(1/2-3/8)/(5/8)=1/5$。

</div>

<div data-mb-solution="solution-rater-ordinal-perfect-correlation" data-mb-for="rater-ordinal-perfect-correlation">

**练习 2.2 解答。** $y=x+1$，两列中心化后的向量相同，方差和协方差都为 $2/3$，所以经验相关系数为一。均值分别为一和二，故 $D_e=2/3+2/3+1=7/3$，$\kappa_2=2(2/3)/(7/3)=4/7$。每对相差一档使 $D_o=1$，这个固定偏差会进入平方分歧，即使中心化后的两列完全相同。

</div>

<div data-mb-solution="solution-rater-ordinal-asymmetric-bounds" data-mb-for="rater-ordinal-asymmetric-bounds">

**练习 2.3 解答。** 均值为 $1/3,2/3$，方差各为 $2/9$，故 $D_e=5/9$。同向排序的乘积和为一，协方差为 $1/3-2/9=1/9$，得到上界 $2/5$。反向排序的乘积和为零，协方差为 $-2/9$，得到下界 $-4/5$。在二元表中 $a=1,b=2,n=3$，共同为一的数目从零到一，$d=5/9$。将这两个端点代入式 (1.1) 也得 $-4/5$ 和 $2/5$。

</div>

<div data-mb-solution="solution-rater-ordinal-score-coding" data-mb-for="rater-ordinal-score-coding">

**练习 2.4 解答。** 原编码下，$D_o=(0+1+1)/3=2/3$。两列边际相同且方差为 $2/3$，故 $D_e=4/3$，$\kappa_2=1/2$。改编码后，平方分歧为 $0,4,4$，故 $D_o=8/3$。各列的均值为 $4/3$，平方平均为 $10/3$，方差为 $14/9$，故 $D_e=28/9$，得到 $\kappa_2=1-(8/3)/(28/9)=1/7$。新编码让两个相邻间距从同为一变成一与二，无法用共同的乘数和常数项实现。

</div>

<div data-mb-solution="solution-rater-ordinal-negative-one" data-mb-for="rater-ordinal-negative-one">

**练习 2.5 解答。** $\kappa_2=-1$ 要求 $2C_{xy}=-D_e$，所以命题 2.1 的三处不等式都必须取等。最后两处分别要求 $\mu_x=\mu_y=\mu$、$\sigma_x=\sigma_y$。由于 $D_e>0$，此共同标准差必须为正。Cauchy–Schwarz 的负向等号条件要求两个中心化向量成负比例，相同的标准差使比例恰为 $-1$，即每项满足 $y_i-\mu=-(x_i-\mu)$。反过来，这些条件使协方差等于 $-\sigma_x^2$ 且 $D_e=2\sigma_x^2$，得到 $-1$。例如 $x=(0,1,2),y=(2,1,0)$ 满足条件。

</div>

## 第三章　固定边际的随机排列

<div data-mb-solution="solution-rater-permutation-small-fiber" data-mb-for="rater-permutation-small-fiber">

**练习 3.1 解答。** 在式 (3.1) 中，$h=0,1,2$ 的分子分别为 $4,12,4$，分母为 $\binom63=20$，概率依次是 $1/5,3/5,1/5$。由 $\alpha=1/3,\beta=1/2$ 得 $d=1/2$，式 (1.1) 给 $\kappa=2(h-1)/3$，对应值为 $-2/3,0,2/3$。观察到 $h=2$ 时已达到最高值，故上尾概率为 $1/5$。

</div>

<div data-mb-solution="solution-rater-permutation-mean-variance" data-mb-for="rater-permutation-mean-variance">

**练习 3.2 解答。** 命题 3.1 给出

$$
\mathbb EH=\frac4{10}=\frac25,\qquad
\operatorname{Var}(H)=\frac{2\cdot2\cdot8\cdot8}{10^2\cdot9}=\frac{64}{225}.
$$

这里 $d=8/25$，$\kappa=(5/8)(H-2/5)$，故均值为零、方差为 $(5/8)^2(64/225)=1/9$。若两边有共同的比例 $p\in(0,1)$，则 $d=2p(1-p)$，式 (3.2) 的分子 $4p^2(1-p)^2$ 恰好与 $d^2$ 相消，只剩 $1/(n-1)$。

</div>

<div data-mb-solution="solution-rater-permutation-asymmetric-tails" data-mb-for="rater-permutation-asymmetric-tails">

**练习 3.3 解答。** 第一列唯一的一所在的位置收到第二列的一的概率是 $2/5$，故 $H=0,1$ 的概率是 $3/5,2/5$。因为 $\alpha=1/5,\beta=2/5$，有 $d=11/25$，故 $\kappa=(10H-4)/11$，对应 $-4/11,6/11$。当观察到 $H=1$，上尾事件为 $\kappa\ge6/11$，绝对值尾部事件为 $|\kappa|\ge6/11$，这里两者都只含 $H=1$，概率均为 $2/5$。上尾的两倍为 $4/5$，与该绝对值尾概率不同。

</div>

<div data-mb-solution="solution-rater-permutation-tied-ordinal" data-mb-for="rater-permutation-tied-ordinal">

**练习 3.4 解答。** 唯一的二等概率地落在三个位置之一。若该位置的第一列评分为 $s\in\{0,1,2\}$，则 $\mu_x=1,\mu_y=2/3$，协方差为 $2s/3-2/3$。经验方差分别为 $2/3,8/9$，均值差平方为 $1/9$，所以 $D_e=5/3$，$\kappa_2=4(s-1)/5$。其值为 $-4/5,0,4/5$，各有概率 $1/3$。直接算方差为 $2(4/5)^2/3=32/75$。由定理 3.3 则得到 $4(2/3)(8/9)/(2(5/3)^2)=32/75$。

</div>

<div data-mb-solution="solution-rater-permutation-degenerate-baseline" data-mb-for="rater-permutation-degenerate-baseline">

**练习 3.5 解答。** 若第二列也全为 $c$，则 $D_e=D_o=0$，$\kappa_2$ 无定义。否则 $D_e=n^{-1}\sum_j(c-y_j)^2>0$，并且每种排列的 $D_o$ 都是同一个和。故 $\kappa_2$ 以概率一等于零，方差为零。$n=1$ 时若两值相同，则无定义，若不相同，则 $D_o=D_e=(x_1-y_1)^2>0$，直接得到零，无需用含 $n-1$ 的公式。

</div>
