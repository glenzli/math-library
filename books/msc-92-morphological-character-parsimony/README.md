# 形态性状的树上简约法

假设四种虚构植物的叶缘只有平滑和锯齿两种记录。把它们放在一棵候选分类树上以后，叶片记录已经固定，内部祖先的状态却没有被观测到。树上最少需要几次性状改变？若从平滑到锯齿和反向变化的代价不同，答案又会怎样改变？

读者需熟悉有限树、集合运算和有限集上的最小值。本册只处理合成形态数据与固定候选树，先说明等代价简约分数怎样计算，再用带权递推区分最优分数、一个实现和全部实现。性状、代价和候选树都是模型的输入；最小分数不是对真实分类史的唯一鉴定。分类入口为 MSC2020 92B10 的类群分类与分支分析部分，见[分类原表](https://msc2020.org/MSC_2020.pdf#page=213)。

1. [固定树上的最少形态改变](01_fitch_parsimony_on_fixed_trees.md)
2. [不同改变带不同代价时，怎样在树上比较](02_weighted_parsimony_and_optimal_assignments.md)
3. [习题解答](SOLUTIONS.md)

经典算法的原始文献：W. M. Fitch，*Toward Defining the Course of Evolution: Minimum Change for a Specific Tree Topology*，[Systematic Zoology 20 (1971), 406–416](https://doi.org/10.2307/2412116)；D. Sankoff，*Minimal Mutation Trees of Sequences*，[SIAM Journal on Applied Mathematics 28 (1975), 35–42](https://doi.org/10.1137/0128004)。本册在有限形态状态下直接证明所用递推。

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
